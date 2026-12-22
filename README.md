# Multiclass separation at every real margin

Lean companion for Joshua Nunley's paper, [Hexagon 2612.05531](https://hexagonmath.org/abs/2612.05531).

How large a margin can orthonormal score directions fit to independent uniform labels on a Gaussian sample? The paper gives the critical dimension per observation at every real margin, for unrestricted choice of the frame and for two restrictions: stability to noise, and access through $o(nd)$ adaptive scalar measurements.

[From the paper to Lean](PROOFS.md) · [Reproducing the checks](VERIFY.md) · [Statements as Lean displays them](evidence/Statements.log)

## What is proved

Theorems 1 and 2 of the paper are proved in Lean from two hypotheses. The hypotheses stand for results that are proved on paper only. They are definitions in the Lean files and appear in every statement that uses them.

| Hypothesis | What it says | Source |
|---|---|---|
| `PressureTheorem` | The pressure formula for a frame with independent uniform labels | Theorem 1 of [2612.05214](https://hexagonmath.org/abs/2612.05214) |
| `Confinement` | The labelled outputs of stable procedures approach the laws of the prediction problem | First half of Lemma 3 of the paper, for the first restriction |

| Claim in the paper | Lean | Needs |
|---|---|---|
| Both curves are continuous and strictly increasing from zero to infinity | `deltaAll_curve`, `deltaRes_curve` | nothing |
| $\delta_{\rm res}=c$ for $t\ge0$ | `res_eq_base` | nothing |
| $c+C^{-1}\lvert t\rvert^3\le\delta_{\rm all}$ and $\delta_{\rm res}\le c+C\lvert t\rvert^3$ near zero | `all_cubic`, `res_cubic` | nothing |
| $c<\delta_{\rm all}$ for $t<0$ | `all_gt_base` | nothing |
| $\delta_{\rm all}\le\delta_{\rm res}$, so $\delta_{\rm all}=c$ for $t\ge0$ | `all_le_res`, `all_eq_base`, `thresholds` | `PressureTheorem` |
| Theorem 1, unrestricted choice, both directions | `unrestricted` | `PressureTheorem` |
| Theorem 1, restricted choice, success on every row with $O(\log n)$ products by one sequence that meets both restrictions | `both_classes` | nothing |
| Theorem 1, failure for matrix products with $o(d)$ columns in total | `products_miss` | nothing |
| Theorem 1, failure for $o(nd)$ scalar questions | `surveys_miss` | nothing |
| Few scalar questions about a Gaussian matrix can be replaced by few matrix products (Theorem 10 of [Zhang and Sun](https://arxiv.org/abs/2612.24697), without rates) | `Simulate.questions_by_products` | nothing |
| Theorem 1, failure for stable procedures | `stable_miss` | `Confinement` |
| Theorem 2, $p\,\alpha_{\rm res}=\Theta(1)$ | `res_le_tail`, `res_ge_tail` | nothing |
| Theorem 2, $p\,\alpha_{\rm all}\le\log a+\log\log a+O(1)$ | `all_ge_tail` | nothing |
| Theorem 2, $p\,\alpha_{\rm all}\ge\log a+\log\log a-O(1)$ | `all_le_tail` | `PressureTheorem` |
| $\delta_{\rm all}<\delta_{\rm res}$ at all sufficiently negative margins | `all_lt_res` | `PressureTheorem` |

No file contains `sorry`, an added axiom or `native_decide`.

## Replay

You need Python 3.10 or later, Git and [elan](https://github.com/leanprover/elan).

```sh
cd lean
lake exe cache get
cd ..
python3 verify.py
```

This compiles every module in a new directory with warnings as errors, follows every constant to its axioms, compares the displayed statements with the stored ones, replays this paper's modules in the Lean kernel and checks that changed statements are rejected. `python3 verify.py records` checks the stored records without Lean. See [VERIFY.md](VERIFY.md).

## Folders

* [lean](lean) holds the modules of this paper. [Order.lean](lean/Order.lean), [Choose.lean](lean/Choose.lean) and [Classes.lean](lean/Classes.lean) are good places to start.
* [lean/Pursuit](lean/Pursuit), [lean/Access](lean/Access) and [lean/Bands](lean/Bands) are copies of modules from [gaussian-projection-pursuit](https://github.com/joshnunley/gaussian-projection-pursuit), [projection-access](https://github.com/joshnunley/projection-access) and [empty-bands](https://github.com/joshnunley/empty-bands). Only their import lines differ. [checks/copies.py](checks/copies.py) has the commits and compares the copies with them.
* [v1.0.0](https://github.com/joshnunley/multiclass-margins/tree/v1.0.0) is the companion cited by version 1 of the paper. Its 36 modules are unchanged here.

## Who wrote this

Joshua Nunley directed this work. OpenAI Codex (GPT-6) contributed extensively to the mathematics and wrote the 36 modules of v1.0.0. Claude (Anthropic) formalized the results for random samples and the thresholds in Lean (92 of the 128 modules in `lean/`, not counting the file that imports them all), working from the written proofs by Codex. The exception is the simulation theorem of Zhang and Sun, for which Claude found and formalized a different proof. The three source repositories state who wrote the copied modules. No human has independently reviewed the Lean files.
