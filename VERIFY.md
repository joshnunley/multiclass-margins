# Reproducing the checks

```sh
cd lean
lake exe cache get
cd ..
python3 verify.py --jobs 8
```

Use Python 3.10 or newer, Git, and Lean with Lake from elan. [lean-toolchain](lean/lean-toolchain) selects Lean 4.33.1, and the [lock file](lean/lake-manifest.json) selects mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its eight dependencies. `MATHLIB_PACKAGES` can name another directory with the same Git checkouts and their compiled files, and `LEAN_BIN` another path to the compiler. `LEAN_COMPILED` can name a copy of the compiled packages on a faster disk, with one folder for each package. The recorded run used such a copy on a node of a Linux cluster.

## What the command does

1. It runs the exact examples in [tests/exact.py](tests/exact.py).
2. It compares every file with [evidence/SHA256SUMS](evidence/SHA256SUMS), and checks that no module declares an axiom or contains `sorry`, `native_decide` or similar.
3. It checks the compiler commit and the revisions of the nine dependencies.
4. It compiles all modules, copied ones included, into a new temporary directory. Warnings are errors. A module may print only axiom reports, and these may name only `propext`, `Classical.choice` and `Quot.sound`.
5. [checks/Statements.lean](checks/Statements.lean) displays the main definitions and statements with their axioms. [checks/Routes.lean](checks/Routes.lean) follows references between theorems and checks that some are present and others absent. [checks/Inspect.lean](checks/Inspect.lean) visits every constant of every module, follows all references through mathlib and lists the axioms it reaches. The outputs must equal the stored ones in [evidence](evidence).
6. It changes seven statements, one at a time, and checks that Lean rejects each changed file.
7. It replays each module of this paper with `leanchecker`, which sends the compiled declarations through the Lean kernel again. The copied modules are not replayed here. Their own repositories do that or describe their checks.

`python3 verify.py records` does step 2 and checks the stored outputs, without Lean. `python3 verify.py tests` runs the examples only.

`python3 checks/copies.py --check DIR` compares the copied modules with their sources, where `DIR` holds clones of the three source repositories.

## What is trusted

The checks trust the Lean compiler and kernel, the compiled mathlib files from the cache, Python, and the machine. The digests detect changes to a known copy and are not signatures. A successful run says that the displayed statements follow from the three axioms above and from the hypotheses that each statement displays. [PROOFS.md](PROOFS.md) says how the statements relate to the paper.

## Exact examples

[tests/exact.py](tests/exact.py) uses integers and rational numbers only.

* For 1,080 projected scores with two through five labels, a sorting algorithm is compared to enumeration of all possible tied sets. With opposing labels and two identical scalar features of size two, every sign has a gap of at most −2√2 on one row, while the zero classifier meets margin −1. This catches a change from a frame to a norm ball.
* The affine-cell test extends a segment by twice the tilt, then minimizes the competing quadratic by another projection. It covers both wall crossings and noncrossings.
* A uniform label bit and three fair tosses give 16 equally likely outcomes. The reciprocal charge 1/12 of the event that all four signs are positive is below the bound 2/16. Removing the initial label prediction breaks the weighted Cauchy inequality.
* In the transport example two scores agree but their labels disagree on mass 1/100. Both the total error and small-set bounds are checked.
* One common truncation can make the two sufficient bounds of the row correction impossible. Two cutoffs work in the required order.
* For each rank from one to five, direct determinant expansion checks the basis factor in the overlap bound. Omitting it fails at every tested rank greater than one.

They are examples, not proofs, and no Lean theorem uses them.
