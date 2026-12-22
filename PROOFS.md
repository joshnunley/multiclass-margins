# From the paper to Lean

Section and equation numbers are those of *Multiclass separation at every real margin*. Declarations have the prefix `Multi.` unless another one is given. The [stored output](evidence/Statements.log) shows the main statements exactly as Lean displays them, with the axioms behind each one.

## Setting

* With $k$ classes, `r` is $k-1$ and labels are elements of `Fin (r + 1)`. `Simplex r` is a choice of the centered vectors $v_\ell$ in $\mathbb R^r$. `simplex_exists` proves that there is one. `Simplex.cone l t` is $K_\ell(t)$.
* `dataLaw r n d` is the law of $n$ independent uniform labels and an independent standard Gaussian $n\times d$ matrix.
* `shortfall Δ t l X U` is $L_t(U)$, and `fitsBy Δ t p U` says that every row fits margin $t$.
* `Access.Procedure Ω n d w r` is a procedure with a seed in `Ω`. Each round asks for a product with $X$ and then one with $X^\top$, each with $w$ columns, and may depend on the seed and all earlier replies. It returns an orthonormal frame. `Survey` is the same for one scalar question $\operatorname{tr}(A^\top X)$ at a time.
* `Band.Stable` is the noise stability of equation (1), with labels and seed shared.
* `Access.Growing n d u` says $d\to\infty$ and $\sqrt{d/n}\to u$.
* `base` is $c(t)$ and `corr` is $h(t)$. `deltaAll` and `deltaRes` are the thresholds. `deltaAll_eq` and `deltaRes_eq` show that they are the extrema in equation (5). They are taken over processes chosen by `Systems` and `Paths`, which exist by `systems_exist` and `paths_exist`.

## Results of other papers

The results listed under Sections 2 to 6 have no unproved hypothesis. The proofs use these theorems, which are proved in the copied modules or here.

* **Theorem 1 of the projection pursuit paper**, the pressure formula, is `Projection.Law.formula_sure` in [Pursuit](lean/Pursuit/MarkedFormula.lean). `pressure_formula` in [Pressure](lean/Pressure.lean) states it for uniform labels, for every invariant law on frames and all sizes with $n/d\to\alpha$.
* **The prediction problem and the tree of a stable rule**, from the projection-access paper, are in [Access](lean/Access). [Raise](lean/Raise.lean) adapts the proof of `Access.Summit.stable_core` to labelled rows.
* **The row correction** of the empty-bands paper is `Band.row_correction` in [Bands](lean/Bands).
* **Theorem 10 of Zhang and Sun** is `Simulate.questions_by_products`, see Section 3.

## Section 2, the threshold formulas

[Label](lean/Label.lean), [Charge](lean/Charge.lean), [Rule](lean/Rule.lean) and [Kernel](lean/Kernel.lean) define the cost and the budget for arbitrary continuous schedules and prices, and build the processes. [Stop](lean/Stop.lean) and [Halt](lean/Halt.lean) stop a path at a sphere. With these, the two formulas satisfy the assumptions of the abstract envelopes in [Envelope](lean/Envelope.lean), [Value](lean/Value.lean) and [Inverse](lean/Inverse.lean). `deltaAll_curve` and `deltaRes_curve` prove continuity, strict increase and that every positive value is taken once.

**Unrestricted choice** (Section 2.2). Below the threshold, [Feas](lean/Feas.lean) and [Extract](lean/Extract.lean) turn frames with vanishing loss into a law on the cones that passes every compatible pair. Above it, [Random](lean/Random.lean), [Close](lean/Close.lean), [Fitting](lean/Fitting.lean) and [Above](lean/Above.lean) take such a law at a stronger margin and correct every row. `unrestricted` in [Choose](lean/Choose.lean) states both directions for measurable procedures, from `pressure_formula`.

## Section 3, restricted choice

**Success.** [Balance](lean/Balance.lean) and [Separate](lean/Separate.lean) find one displacement for all prices. [Discrete](lean/Discrete.lean), [Steady](lean/Steady.lean) and [Core](lean/Core.lean) put it on the inputs of the prediction problem of the projection-access paper. [Tinted](lean/Tinted.lean), [Sketch](lean/Sketch.lean) and [Pursue](lean/Pursue.lean) run it as a procedure with matrix products, followed by the correction of Section 4. `rows_meet` in [Succeed](lean/Succeed.lean) is the result with labels carried by the seed, and `products_meet` in [Named](lean/Named.lean) the result for given labels: a deterministic procedure for each size, at most $K(\log n+1)$ rounds with $r$ columns, every row fits with probability tending to one, and the sequence is stable. `survey_exists` in [Survey](lean/Survey.lean) counts scalar questions, and `both_classes` in [Classes](lean/Classes.lean) collects everything.

**Failure for matrix products.** The rows of a transcript give a law of increments and shifts of single rows ([Preface](lean/Preface.lean), [Roster](lean/Roster.lean), [Ledger](lean/Ledger.lean)). If its loss were small, a limit of such laws ([Course](lean/Course.lean), [Chart](lean/Chart.lean)) would give a displacement for every price ([Retrace](lean/Retrace.lean), [Refute](lean/Refute.lean)). `products_floor` in [Failure](lean/Failure.lean) is a bound at finite sizes: $m$ rounds of width $w$ with $(m+1)(w+1)\le\kappa d$ reach a small loss only with exponentially small probability, or when the labels are out of balance. `products_miss` is the limit. The labels may be any function of the seed with the uniform law, so a procedure knows them.

**Failure for scalar questions.** `surveys_floor` and `surveys_miss` in [Reduce](lean/Reduce.lean) derive it from `products_floor` and `Simulate.questions_by_products`. The bound allows $\kappa nd$ questions for a small constant $\kappa$, not only $o(nd)$.

**Scalar questions by matrix products.** `Simulate.questions_by_products` in [Simulation](lean/Simulation.lean) is Theorem 10 of [Zhang and Sun](https://arxiv.org/abs/2612.24697) without explicit rates. For $n+d\le C_0N$, a procedure with its own coins and at most $\varepsilon N$ rounds, each with one forward and one backward product with a single vector, on a Gaussian matrix finds the exact answers to any $\kappa N^2$ adaptive scalar questions about a second Gaussian matrix. The operator norm of the difference of the two matrices is at most $\varepsilon\sqrt N$, except with exponentially small probability. The statement does not mention margins or frames, so that other papers can use it. `survey_by_products` in [Reduce](lean/Reduce.lean) is the form for procedures that return frames.

The proof differs from the published one. A machine answers the questions from its own coins and keeps the projection onto what is known ([State](lean/State.lean), [Walk](lean/Walk.lean)). When a row or column direction becomes known too well, it reveals that direction by one product ([Pick](lean/Pick.lean)). [Inv](lean/Inv.lean) and [Moves](lean/Moves.lean) keep the known variance in every direction small and bound the number of products. Both matrices are sums of the same coins with adaptive coefficients ([Adaptive](lean/Adaptive.lean)), and the variance of their difference has an exact formula ([Chain](lean/Chain.lean), [Couple](lean/Couple.lean)). The operator norm is bounded with exponential moments and a random rounding of the two test vectors to a grid ([Rounding](lean/Rounding.lean), [Opnorm](lean/Opnorm.lean), [Cover](lean/Cover.lean)). [Protocol](lean/Protocol.lean) writes the machine as a procedure with matrix products.

**Failure for stable procedures.** `stable_miss` in [Calm](lean/Calm.lean) proves it, and `either_class` in [Classes](lean/Classes.lean) joins it with the failure for scalar questions. The paper describes the limits of all labelled outputs first (Lemma 3) and then bounds their loss. The Lean proof needs less: it shows that an output with a small loss would give a law of rows that cannot exist. The first statement of Lemma 3 itself is not a Lean theorem.

1. `tree_rows` in [Raise](lean/Raise.lean) takes a rule that changes little under noise and whose output lies in a closed set with a fixed probability. It gives finitely many rows on a tree of correlated samples, with outputs near that set. The increments pass all tests with cosines, even when the phase depends on the row ([Sprout](lean/Sprout.lean)). The later shifts are bounded up to a small slack.
2. [Planted](lean/Planted.lean) puts the labels in front of the rows. The phases absorb the labels. The rows then satisfy the finite conditions of [Chart](lean/Chart.lean).
3. `loose_floor` in [Room](lean/Room.lean) shows that all limits of such rows have a loss above one fixed level, however many steps they have. Large displacements are cut at a bounded level and the small error is corrected ([Trim](lean/Trim.lean), [Unroll](lean/Unroll.lean)). `no_draft` in [Chart](lean/Chart.lean) passes the bound to finite families of rows.
4. [Calm](lean/Calm.lean) treats the seed. By Markov's inequality most seeds give a rule that is itself stable, and by the law of large numbers most have nearly equal shares of the labels.

## Section 4, every row

The correction is `Band.row_correction` in [Bands](lean/Bands), from the empty-bands repository. The 36 modules of v1.0.0 also contain an abstract version ([Frame](lean/Frame.lean), [Polar](lean/Polar.lean), [Descent](lean/Descent.lean), [Iteration](lean/Iteration.lean), [Rows](lean/Rows.lean), [Calibration](lean/Calibration.lean), [Transfer](lean/Transfer.lean)), which the new results do not use. They do use its estimates for a transport between a sample and a law ([Transport](lean/Transport.lean), [Coupling](lean/Coupling.lean)).

## Section 5, near margin zero

* `res_eq_base` in [Zero](lean/Zero.lean) proves $\delta_{\rm res}(t)=c(t)$ for $t\ge0$. [Sym](lean/Sym.lean) has the symmetry of the classes and [Line](lean/Line.lean) the straight schedule.
* `all_ge_cube` in [Lower](lean/Lower.lean) proves $\delta_{\rm all}(t)\ge c(t)+C_r\,(h(t)-c(t))^3$ for **every** $t<0$, with the explicit constant `lowC r`. Hence `all_gt_base` and `all_cubic`. [Block](lean/Block.lean), [Cut](lean/Cut.lean), [Turn](lean/Turn.lean) and [Reopt](lean/Reopt.lean) bound the rare wall crossings. [LowerRes](lean/LowerRes.lean) has the same bound for $\delta_{\rm res}$, so that neither bound needs the comparison of the thresholds.
* `res_cubic` in [ResCubic](lean/ResCubic.lean) proves the upper bound for $\delta_{\rm res}$ from [Convex](lean/Convex.lean) and [Gain](lean/Gain.lean).
* `all_le_res` in [Order](lean/Order.lean) compares the thresholds: the frames of `products_meet` fit every row, so `unrestricted` excludes $\delta_{\rm res}(t)<\delta_{\rm all}(t)$. It needs the uniform law on frames, which [Haar](lean/Haar.lean) constructs. `all_eq_base` and `thresholds` follow.

## Section 6, rare violations

Here $a>0$, $t=-\sqrt2\,a$ and `tail a` is $p=\mathbb P\{N(0,1)>a\}$.

* `res_le_tail` in [Tails](lean/Tails.lean) proves $\delta_{\rm res}(t)\le p$ for $a\ge0$, for every number of classes. The paper has $rp$.
* `res_ge_tail` in [Rarity](lean/Rarity.lean) proves $\delta_{\rm res}(t)\ge p/(306k)$ for $a\ge1$, with [Rank](lean/Rank.lean) for the rank one prices.
* `all_ge_tail` in [Load](lean/Load.lean) proves $p\,\alpha_{\rm all}(t)\le\log a+\log\log a+1+4(8k-3)$ once $\log a\ge2(8k-3)$, with [Soften](lean/Soften.lean) for the price.

* `all_le_tail` in [Capacity](lean/Capacity.lean) proves $p\,\alpha_{\rm all}(t)\ge\log a+\log\log a-C$ for all large $a$. `all_lt_res` then gives $\delta_{\rm all}(t)<\delta_{\rm res}(t)$ for all sufficiently negative $t$.

The proof of `all_le_tail` is a second moment over a uniform frame, as in the paper, with these steps.

1. [Uniform](lean/Uniform.lean) and [Flag](lean/Flag.lean) write a uniform frame as the Gram–Schmidt frame of Gaussian columns. With [Angle](lean/Angle.lean), `flag_small` bounds a moment of the inverse sines between several images of fixed vectors and prescribed vectors. It takes the place of the density of the overlap of two frames.
2. [Tilt](lean/Tilt.lean) and [Reweight](lean/Reweight.lean) build bounded weights that vanish off the cone and have mean one and no first moments. The indicator of the cone is changed on the unit ball only. By the Mehler kernel ([Mehler](lean/Mehler.lean), [Twin](lean/Twin.lean)), their correlation under two frames is of second order in a small overlap.
3. `meet_paid` in [Facing](lean/Facing.lean) is the scalar estimate at large overlaps, from [Overlap](lean/Overlap.lean).
4. `frame_moment` in [Moment](lean/Moment.lean) bounds the second moment over pairs of frames by a constant that does not depend on the dimension, with [Spread](lean/Spread.lean) for small overlaps.
5. `fit_chance` turns this into a lower bound on the probability that some frame fits every row. `unrestricted` says that this probability tends to zero below the threshold.

Of the modules of v1.0.0, this proof uses only [Overlap](lean/Overlap.lean). [Determinant](lean/Determinant.lean), [Basis](lean/Basis.lean), [Weight](lean/Weight.lean), [Second](lean/Second.lean) and [SeparationCost](lean/SeparationCost.lean) check steps of the written argument from stated inputs.

## The other modules of v1.0.0

These prove single steps from stated inputs.

* The results above use [Trial](lean/Trial.lean) for costs as squared norms, [Normal](lean/Normal.lean), [Wall](lean/Wall.lean) and [Completion](lean/Completion.lean) for projections and wall crossings, and [Reciprocal](lean/Reciprocal.lean), [Rare](lean/Rare.lean) and [Soft](lean/Soft.lean) for rare violations.
* They do not use [Cone](lean/Cone.lean), [Cooling](lean/Cooling.lean), [Separation](lean/Separation.lean) and [Grid](lean/Grid.lean), or [Derivative](lean/Derivative.lean), [Smooth](lean/Smooth.lean), [Isotropic](lean/Isotropic.lean), [Upper](lean/Upper.lean), [Pair](lean/Pair.lean), [Terminal](lean/Terminal.lean) and [Cubic](lean/Cubic.lean), which prove the cubic bounds given Gaussian estimates.

[checks/Routes.lean](checks/Routes.lean) lists selected dependencies between theorems, including dependencies that must be absent. For example, `products_miss`, `surveys_miss` and `stable_miss` do not reach the pressure formula, and `all_le_tail` does.
