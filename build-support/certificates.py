"""Rebuild the binary witnesses specified in the packed Lean modules, then check those modules."""
from concurrent.futures import ProcessPoolExecutor
import hashlib
import os
from pathlib import Path
import re
import shlex
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SHARDS = ROOT / "Erdos197Density/Rows/ShortCoverChecks"
CASE = re.compile(r"^public theorem certificate : Walk\.Accepted (\d+) (\d+) \[(.*?)\] (true|false) :=", re.M)
GOAL = re.compile(r"\((true|false), (\d+), (\d+)\)")
SOURCE_DIGEST = re.compile(r"^-- Binary input SHA-256 ([0-9a-f]{64})$", re.M)


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def restore(source):
    from packing import blobs

    text = source.read_text()
    expected = SOURCE_DIGEST.search(text).group(1)
    target = source.with_suffix(".bin")
    if target.exists() and digest(target) == expected:
        return
    fd, temporary = tempfile.mkstemp(prefix=target.name + ".", dir=target.parent)
    try:
        h = hashlib.sha256()
        with os.fdopen(fd, "wb") as out:
            for length, mask, goals, inherited in CASE.findall(text):
                bounds = [{"kind": "joint" if joint == "true" else "single", "gap": int(gap), "upper": int(upper)}
                          for joint, gap, upper in GOAL.findall(goals)]
                for chunk in blobs(int(length), int(mask), bounds, inherited == "true"):
                    out.write(chunk)
                    h.update(chunk)
        if h.hexdigest() != expected:
            raise ValueError(f"regenerated witness differs from {source.name}")
        os.replace(temporary, target)
    finally:
        Path(temporary).unlink(missing_ok=True)


def native_library():
    out = ROOT / ".lake/short-cover-walk"
    out.mkdir(parents=True, exist_ok=True)
    library = out / "columns.so"
    cpp = Path(__file__).with_name("columns.cpp")
    if not library.exists() or library.stat().st_mtime_ns < cpp.stat().st_mtime_ns:
        with tempfile.TemporaryDirectory(dir=out) as temp:
            built = Path(temp) / library.name
            flags = ["-O3", "-std=c++17", "-shared", "-fPIC"]
            subprocess.run([*shlex.split(os.environ.get("CXX", "c++")), *flags, str(cpp), "-o", str(built)], check=True)
            built.replace(library)


def check_modules(files, workers):
    prefix = "Erdos197Density.Rows.ShortCoverChecks."
    for start in range(0, len(files), workers):
        if start % (workers * 16) == 0:
            print(f"Checking module {start + 1} of {len(files)}", flush=True)
        names = [prefix + p.stem for p in files[start:start + workers]]
        subprocess.run(["lake", "-q", "build", *names], cwd=ROOT, check=True)


def main():
    workers = int(os.environ.get("JOBS", "8"))
    if workers < 1:
        raise ValueError("JOBS must be positive")
    native_library()
    shards = sorted(SHARDS.glob("Packed*.lean"))
    print(f"Preparing {len(shards)} certificate shards with {workers} workers", flush=True)
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for _ in pool.map(restore, shards, chunksize=1):
            pass
    # Lake checks the entire transitive build trace in one pass on an incremental build.
    cached = subprocess.run(["lake", "--no-build", "-q", "build", "Erdos197Density.Rows.ShortProduction.Verified"],
                            cwd=ROOT, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    if cached.returncode == 0:
        return
    check_modules(shards, workers)
    check_modules(sorted(SHARDS.glob("Family*.lean")), workers)


if __name__ == "__main__":
    main()
