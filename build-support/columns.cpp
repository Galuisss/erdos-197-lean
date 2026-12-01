#include <algorithm>
#include <cstdint>
#include <vector>

using std::vector;
using Word = std::uint64_t;

// Untrusted witness producer for the packed Lean checker.
extern "C" void transpose(const Word* rows, int count, int columns, int words, Word* out) {
    for (int bit = 0; bit < columns; ++bit) {
        for (int i = 0; i < count; i += 64) {
            Word value = 0;
            for (int k = 0; k < std::min(64, count - i); ++k)
                value |= ((rows[i + k] >> bit) & 1) << k;
            out[bit * words + i / 64] = value;
        }
    }
}

// Color both input and output pairs oppositely to route each color through
// one half-size Beneš network. The outer stages select the two subnetworks.
static void switches(const vector<int>& dest, int height, int depth, int stride,
                     int offset, int words, Word* masks) {
    const int n = dest.size();
    auto set = [&](int stage, int i) {
        const int p = offset + stride * i;
        masks[stage * words + p / 64] |= Word(1) << (p % 64);
    };
    if (n == 2) {
        if (dest[0] != 0) set(depth, 0);
        return;
    }
    vector<int> inverse(n), color(n, -1), todo;
    for (int i = 0; i < n; ++i) inverse[dest[i]] = i;
    for (int i = 0; i < n; ++i) {
        if (color[i] >= 0) continue;
        color[i] = 0;
        todo.push_back(i);
        while (!todo.empty()) {
            const int a = todo.back();
            todo.pop_back();
            for (int b : {a ^ 1, inverse[dest[a] ^ 1]}) {
                if (color[b] < 0) {
                    color[b] = 1 - color[a];
                    todo.push_back(b);
                }
            }
        }
    }
    vector<int> subnet[2] = {vector<int>(n / 2), vector<int>(n / 2)};
    for (int i = 0; i < n; ++i) subnet[color[i]][i / 2] = dest[i] / 2;
    for (int i = 0; i < n; i += 2) {
        if (color[i]) set(depth, i);
        if (color[inverse[i]]) set(2 * height - 2 - depth, i);
    }
    switches(subnet[0], height, depth + 1, stride * 2, offset, words, masks);
    switches(subnet[1], height, depth + 1, stride * 2, offset + stride, words, masks);
}

extern "C" void route_dest(const int* dest, int height, Word* masks) {
    const int n = 1 << height;
    switches(vector<int>(dest, dest + n), height, 0, 1, 0, (n + 63) / 64, masks);
}
