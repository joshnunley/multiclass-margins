# Multiclass separation at every real margin

Proof companion for Joshua Nunley's paper, prepared for version 1.0.0.

How well can an orthonormal score frame fit independent uniform labels in a Gaussian sample? The paper studies the limiting dimension per observation, with the number of classes fixed and no intercept. It treats unrestricted choice, stability of the ordered frame and access to a vanishing fraction of the matrix through adaptive scalar linear measurements. The last two give the same critical curve. At negative margins both curves rise above the continued squared-distance formula. For sufficiently negative margins the two curves separate.

**Verification is partial.** The Lean files prove specific implications in the paper. The underlying projection laws, the finite-label extension, the probabilistic estimates and the passage to the random sample require written proofs. Neither headline theorem is verified end to end. This repository contains no proof by numerical approximation.

## Replay

Use Python 3.10 or later, Bash and elan with the pinned Lean toolchain. Run from the root of a clean checkout.

```sh
python3 -B verify.py
```

The command checks the source inventory, runs rational diagnostics, fetches the mathlib cache on first use if needed, compiles the local modules into a new temporary directory, inspects named axiom reports, traces selected proof dependencies and exercises negative controls. Read [replay instructions](VERIFY.md) for cache assumptions, log-only checks and limitations.

## Where to start

* [Proof guide](PROOFS.md) connects the statements and assumptions to the paper, equation by equation.
* [Threshold formulas](lean/Value.lean) and [inversion](lean/Inverse.lean) handle nonattained infima and the order of the extrema.
* [Simultaneous feasibility](lean/Separation.lean) and [finite grid](lean/Grid.lean) implement the separation argument.
* [Transport to a margin](lean/Transfer.lean) combines labeled coupling estimates with [orthonormalization](lean/Polar.lean) and local descent estimates.
* [Negative lower correction](lean/Cubic.lean) combines [projection geometry](lean/Wall.lean) and [two completions](lean/Pair.lean). The [upper correction](lean/Upper.lean) uses the loss from averaging two Jacobians.
* [Restricted obstruction](lean/Rare.lean), [logarithmic determinant estimate](lean/Determinant.lean), [large overlaps](lean/Basis.lean) and [load comparison](lean/SeparationCost.lean) give parts of the rare-event argument.
* [Exact diagnostics](tests/exact.py), [pinned sources](evidence/sources.sha256) and [recorded replay](evidence/clean.log) are separate from the proofs.

For example, with three labels the distance calculation at zero margin gives 5/12 per score dimension. The relevant sector has angle 120 degrees and its polar has angle 60 degrees. In [Derivative.lean](lean/Derivative.lean), `Multi.wedge` checks the arithmetic from those angles and the equality of the two energies. The geometric description and Gaussian weighting are written inputs.

## Provenance

The paper cites [Gaussian projection pursuit with several fitted scores](https://hexagonmath.org/2612.05214v1) for the marked unrestricted input and *Stable Gaussian projections and adaptive linear measurements* for the unmarked restricted input. The retraction and local descent arguments in [Frame](lean/Frame.lean) and [Descent](lean/Descent.lean) adapt selected results from the same author's *Empty bands in Gaussian samples* companion. All required local proof sources are included. No other paper repository is needed to run these checks.

OpenAI Codex (GPT-6) contributed to the mathematical arguments, text, proof code and technical reviews. A successful replay establishes the declarations and diagnostics described here. It does not certify the paper's entire mathematical content.
