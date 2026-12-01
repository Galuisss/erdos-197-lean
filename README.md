# A density-one approximation to Erdős 197

*A density-one approximation to the Erdős–Graham two-set permutation problem*

A set is permutable if its elements can be listed without a monotone three-term arithmetic progression appearing as a subsequence. The theorem `Erdos197Density.construction` partitions the positive integers into three permutable sets $R,B,E$. Writing $S(X)$ for the number of elements of $S$ up to $X$, it gives

$$
R(X)=\frac X2+O\!\left(\frac{X}{\log X}\right),\qquad
B(X)=\frac X2+O\!\left(\frac{X}{\log X}\right),\qquad
E(X)=O\!\left(\frac{X}{\log X}\right).
$$

For every $\lambda>2$, `Erdos197Density.window_density_gap` gives a $\delta_\lambda>0$ such that every permutable set misses at least $\delta_\lambda N$ integers in $[N,\lambda N]$ for all sufficiently large $N$. The theorem `Erdos197Density.doubling_sharpness` treats the endpoint $\lambda=2$. The statements are in [Statements.lean](Erdos197Density/Statements.lean), with proofs in [DensityAssembly.lean](Erdos197Density/DensityAssembly.lean), [WindowProof.lean](Erdos197Density/WindowProof.lean), and [Doubling.lean](Erdos197Density/Doubling.lean).

For the extremal upper and lower densities $\alpha$ and $\beta$, the theorem `Erdos197Density.density_bounds : DensityStatement` proves $2/3\leq\alpha\leq39/41$ and $1/2\leq\beta\leq17/18$. The single- and joint-difference estimates follow from 1,011 complete-row bounds and 960 reduced short-row bounds. [Density theorem](Erdos197Density/CertifiedDensity.lean) · [Certificate assembly](Erdos197Density/RequiredNumericBounds.lean)

Install [elan](https://github.com/leanprover/elan), Python 3.10 or later, and a C++17 compiler. From a Linux checkout, run

```sh
./build.sh
```

This downloads the mathlib cache, reconstructs the short-row witnesses and the complete-row bit planes, builds the proofs, and prints the axiom audit. The first build uses eight workers by default. Set `JOBS` to adjust parallelism. The pinned toolchain is Lean **4.35.0**, with mathlib and its dependencies pinned in `lake-manifest.json`. Subsequent builds reuse the witnesses and Lake cache.

```sh
lake build
lake env lean Erdos197Density/FinalAudit.lean
```

To verify the 1,011 complete-row inputs separately, run `python3 -B build-support/complete/rows.py` followed by `lake build Erdos197Density.Rows.CompleteBatch.Inputs`.

The repository contains the source dependencies of the [public entry point](Erdos197Density.lean) and its [axiom audit](Erdos197Density/FinalAudit.lean). The audited proofs use `propext`, `Classical.choice`, and `Quot.sound`. Code is distributed under the [Apache License 2.0](LICENSE).
