"""Reconstruct complete-row bit planes and their stable compaction witnesses."""
from array import array
import ctypes
import gzip
import hashlib
from pathlib import Path
import os
import shlex
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "Erdos197Density/Rows/CompleteBatch/Data"
ARCHIVE = Path(__file__).with_name("kept.gz")
LAST = 191
WORD = ctypes.c_uint64
LOW64 = (1 << 64)-1


def transposer():
    cpp = ROOT / "build-support/columns.cpp"
    target = ROOT / ".lake/short-cover-walk/columns.so"
    target.parent.mkdir(exist_ok=True, parents=True)
    if not target.exists() or target.stat().st_mtime_ns < cpp.stat().st_mtime_ns:
        with tempfile.TemporaryDirectory(dir=target.parent) as temporary:
            library = Path(temporary) / target.name
            subprocess.run([*shlex.split(os.environ.get("CXX", "c++")), "-O3", "-std=c++17", "-shared", "-fPIC", str(cpp), "-o", str(library)],
                           check=True)
            library.replace(target)
    proc = ctypes.CDLL(str(target)).transpose
    proc.argtypes = [ctypes.POINTER(WORD), ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.POINTER(WORD)]
    proc.restype = None
    return proc


def columns(words, n, transpose):
    stride = (len(words)+63)//64
    result = []
    for offset in range(0, n, 64):
        size = min(n-offset, 64)
        values = array("Q", ((w >> offset) & LOW64 for w in words))
        out = (WORD * (stride*size))()
        transpose((WORD*len(values)).from_buffer(values), len(values), size, stride, out)
        data = bytes(out)
        result.extend(int.from_bytes(data[i:i+8*stride], "little") for i in range(0, len(data), 8*stride))
    return result


def compact(keep, width):
    """Move each surviving row to its rank, one binary distance at a time."""
    mask = (1 << width)-1
    gaps = (mask ^ keep) << 1 & mask
    live = keep
    stages = []
    distance = 1
    while distance < width:
        parity = gaps
        shift = 1
        while shift < width:
            parity ^= (parity << shift) & mask
            shift *= 2
        movers = live & parity
        dest = movers >> distance
        if dest:
            stages.append((distance, dest))
        live = (live ^ movers) | dest
        gaps &= ~parity
        distance *= 2
    assert live == (1 << keep.bit_count()) - 1
    return stages


def layers():
    previous = [0]
    with gzip.open(ARCHIVE, "rb") as archive:
        for n in range(1, LAST+1):
            stride = (len(previous)+7)//8
            masks = [archive.read(stride) for _ in range(2)]
            if any(len(v) != stride for v in masks):
                raise ValueError(f"truncated complete-row witness at length {n}")
            words = [word | (bit << (n-1)) for bit, data in enumerate(masks)
                     for i, word in enumerate(previous) if (data[i//8] >> (i%8)) & 1]
            yield n, len(previous), words, [int.from_bytes(data, "little") for data in masks]
            previous = words
        if archive.read(1):
            raise ValueError("extra data after last complete-row layer")


def routing(masks, size):
    for bit, keep in enumerate(masks):
        moves = [(shift, f"m{bit}_{shift}", dest) for shift, dest in compact(keep, size)]
        yield bit, keep, moves


def route_records(routes):
    for bit, keep, moves in routes:
        yield f"keep{bit}", keep
        for _, key, dest in moves:
            yield key, dest


def store(path, records, row_count, *, generating_source=False):
    width = (row_count+7)//8
    data = b"".join(x.to_bytes(width, "little") for _, x in records)
    # Lake tracks the Lean source; bind the external literal bytes to that source as well.
    identity = "-- Binary input SHA-256 " + hashlib.sha256(data).hexdigest()
    if not generating_source and identity not in path.with_suffix(".lean").read_text().splitlines():
        raise ValueError(f"reconstructed literal differs from the certificate source: {path.name}")
    if not path.exists() or path.read_bytes() != data:
        with tempfile.TemporaryDirectory(dir=path.parent) as temporary:
            staged = Path(temporary) / path.name
            staged.write_bytes(data)
            staged.replace(path)
    return identity


def restore():
    transpose = transposer()
    for n, size, words, masks in layers():
        table = OUT / f"Table{n:03d}.bin"
        moves = OUT / f"Check{n:03d}.bin"
        store(table, enumerate(columns(words, n, transpose)), len(words))
        store(moves, route_records(routing(masks, size)), size)


if __name__ == "__main__":
    restore()
