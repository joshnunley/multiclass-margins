# Reproducing the checks

Run the following command at the root of a clean copy.

```sh
python3 -B verify.py
```

## Environment

Use Python 3.10 or newer, Bash, Git, Lean and Lake. Only the Python standard library is used. With elan installed, [lean-toolchain](lean/lean-toolchain) selects Lean 4.33.1 at commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The [Lake file](lean/lakefile.toml) and [lock file](lean/lake-manifest.json) select mathlib v4.33.1 at `0df444a360eaa60ab8c11dca51a86af692955474` and its eight transitive dependencies.

If the project has no dependency cache, the driver invokes `lake exe cache get` under `lean/`. Allow network access and disk space for the compiler, packages and binary cache. For offline use, set `MATHLIB_PACKAGES` to an absolute directory containing the pinned Git checkouts with their built libraries. Use the pinned compiler on PATH or set `LEAN_BIN` to its absolute path. The recorded runs used the offline method on Linux x86-64 with Python 3.12.11. Network bootstrap has not been exercised in those runs.

## Replay stages

1. [verify.py](verify.py) checks the [source hashes](evidence/sources.sha256), module inventory and import order. It runs the exact diagnostics below.
2. [check.sh](lean/check.sh) checks the compiler and all nine Git HEADs through [dependencies.py](lean/dependencies.py), then compiles every project module in [dependency order](lean/modules.txt). No previous project output is reused. Local artifacts go into a fresh temporary directory. Warnings are fatal.
3. The [axiom reader](lean/inspect_reports.py) matches names and complete report order to each module. It accepts only `propext`, `Classical.choice` and `Quot.sound`. The driver tests rejection of a forbidden axiom, a renamed theorem, missing reports and duplicated reports. The script's initial source scan is a guardrail. The named Lean reports supply the transitive axiom dependencies.
4. [Routes.lean.in](lean/Routes.lean.in) traverses declaration bodies, including opaque theorem proofs, for selected dependencies inside the project. For example the all-row conclusion reaches the polar normalizer. The cubic lower implication reaches the two-completion variation and wall estimate. The strict capacity comparison uses the second-moment and reciprocal-weight inequalities, with separate inputs for the overlap integral. The route checks include expected absences. They do not interpret hypotheses or establish mathematical independence. See [PROOFS.md](PROOFS.md).
5. The driver rechecks the source inventory and prints `Fresh Lean and exact checks passed.` on success.

## Exact diagnostics

[tests/exact.py](tests/exact.py) uses integers and rational numbers throughout.

* For 1,080 projected scores with two through five labels, a sorting algorithm is compared to enumeration of all possible tied sets. It checks the normal orientation and complementary slackness. With opposing labels and two identical scalar features of size two, every sign has a gap of at most −2√2 on one row. The zero classifier meets margin −1. This catches a change from a frame to a norm ball.
* The affine-cell test extends a segment by twice the tilt, then minimizes the competing quadratic by another projection. It covers both wall crossings and noncrossings. The same test would fail without a reoptimization allowance.
* A uniform label bit and three independent fair tosses give 16 equally likely outcomes. Let `f` indicate that all four signs are positive. For prices 1/2, 1/2, 3/4, 1 the reciprocal charge is 1/12, below the bound 2/16. Summing squared predictor increments agrees with the residual formula. Weighting each increment by the reciprocal price attains equality in weighted Cauchy. Removing the initial label prediction breaks that inequality. A separate fresh-sign example distinguishes prediction before a draw from prediction after it.
* In the transport example, two scores agree but their labels disagree on mass 1/100. Projecting to the correct class costs 289/200 in mean square. Both the total error and small-set bounds are checked.
* A target with tail second moment 1/M above one tests an initial tolerance equal to the selected set fraction. Using one common truncation can make the two sufficient bounds impossible. Two cutoffs work in the required order.
* For each rank from one to five the normals have Gram `G=(I+11ᵀ)/2`. In those basis coordinates take overlap `R=I−G⁻¹/100`. Direct determinant expansion checks the basis factor. Omitting it fails at every tested rank greater than one.

These examples are diagnostics. They do not estimate a Gaussian probability or substitute for a limit argument.

## Archived evidence and trust boundary

`python3 -B verify.py tests` checks the source inventory and runs the examples only. `python3 -B verify.py records` checks the [record inventory](evidence/records.sha256), parses the [clean transcript](evidence/clean.log) and reruns the report damage tests. It does not compile or rerun the examples.

The recorded allocation used a node-local copy of the toolchain and cached libraries for speed. [mirror.py](evidence/mirror.py) compared each regular file present in that copy against its counterpart in the pinned installation and recorded per-tree aggregates in [mirror.log](evidence/mirror.log). The optional `LEAN_BINARY_MIRROR` variable is for this deployment only. Leave it unset for normal replay. Git HEAD checks do not authenticate binary caches, local edits or compiler provenance. As in a standard Lean build, the toolchain, dependency binaries, interpreter and host environment are trusted. The manifests detect changes relative to a known copy. They are not signatures.
