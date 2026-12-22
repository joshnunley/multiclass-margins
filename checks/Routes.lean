import All
import Lean
/-! Dependencies between theorems. Traverse references in declaration
bodies inside the Multi and Simulate namespaces, including opaque theorem proofs.
Type signatures alone are not traversed as separate dependencies. -/
open Lean
namespace Routes

def localName (n : Name) : Bool :=
  (`Multi).isPrefixOf n || (`Simulate).isPrefixOf n ||
    (n.toString.startsWith "_private." && (n.toString.contains "Multi." || n.toString.contains "Simulate."))

partial def routes (env : Environment) (root : Name) :
    Std.HashMap Name (List Name) := Id.run do
  let mut table := (∅ : Std.HashMap Name (List Name)).insert root [root]
  let mut queue := #[root]
  let mut i := 0
  while h : i < queue.size do
    let cur := queue[i]
    i := i + 1
    let some info := env.find? cur | continue
    let some e := info.value? true | continue
    for child in e.getUsedConstants do
      if localName child && !table.contains child then
        table := table.insert child (child :: table.getD cur [])
        queue := queue.push child
  return table

def tests : List (Name × List Name × List Name) :=
  [(`Multi.Transport.calibrate, [`Multi.Transport.scaled], [`Multi.Transport.Plan.all_rows]),
   (`Multi.Game.value,
    [`Multi.Game.cost_test,
     `Multi.Game.cost_worst,
     `Multi.Trial.squared,
     `Multi.Game.lower,
     `Multi.Game.le_worst], [`Multi.Game.increasing]),
   (`Multi.Game.inverse,
    [`Multi.Game.increasing,
     `Multi.Game.uniform,
     `Multi.Trial.convex,
     `Multi.Game.root_lipschitz,
     `Multi.Trial.shift,
     `Multi.Game.strict], [`Multi.Game.value]),
   (`Multi.Game.stronger,
    [`Multi.Game.shift,
     `Multi.Game.pos], [`Multi.Game.inverse]),
   (`Multi.LawTest.scaling,
    [`Multi.LawTest.obstruction,
     `Multi.LawTest.away,
     `Multi.Trial.entry,
     `Multi.Trial.squared], [`Multi.Game.value]),
   (`Multi.Region.price_close,
    [`Multi.Region.simultaneous,
     `Multi.Region.dual,
     `Multi.Region.joint,
     `Multi.Region.mixture], [`Multi.LawTest.scaling]),
   (`Multi.Transport.Plan.all_rows,
    [`Multi.Transport.Plan.correction,
     `Multi.Transport.coupling,
     `Multi.Transport.Entry.Valid.bound,
     `Multi.Transport.Entry.Valid.rows,
     `Multi.Patch.Run.Estimates.everyRow,
     `Multi.Patch.Run.Estimates.iterate,
     `Multi.Patch.Run.Estimates.step,
     `Multi.Patch.repair,
     `Multi.Patch.descent,
     `Multi.Patch.contraction,
     `Multi.Patch.tangent_bound,
     `Multi.Patch.tangent_gram,
     `Multi.Patch.frames,
     `Multi.Patch.frame_next,
     `Multi.Patch.normalizes,
     `Multi.Patch.retract,
     `Multi.transfer,
     `Multi.difference], [`Multi.logarithmic]),
   (`Multi.Tilt.full,
    [`Multi.Tilt.test,
     `Multi.Tilt.pointwise,
     `Multi.Terminal.gain,
     `Multi.Terminal.absorb,
     `Multi.Completion.Symmetric.expand,
     `Multi.Completion.Symmetric.local_bound,
     `Multi.variation,
     `Multi.Completion.allowance,
     `Multi.Completion.reopt,
     `Multi.Projection.saved,
     `Multi.Projection.crossing,
     `Multi.Projection.far_normal,
     `Multi.Projection.lipR,
     `Multi.Projection.firm,
     `Multi.Trial.squared,
     `Multi.Game.below], [`Multi.smooth_upper]),
   (`Multi.smooth_upper,
    [`Multi.Projection.Smoothing.smoothing,
     `Multi.Projection.smoothPoint,
     `Multi.Projection.cross,
     `Multi.Projection.remainder,
     `Multi.Projection.lipP,
     `Multi.saving,
     `Multi.variance,
     `Multi.smooth_scale,
     `Multi.Game.upper], [`Multi.Tilt.full]),
   (`Multi.Rare.comparison,
    [`Multi.Rare.second_moment,
     `Multi.Rare.capacity,
     `Multi.Rare.all_schedules,
     `Multi.Rare.Detects.lower,
     `Multi.Rare.Grid.obstruction,
     `Multi.Rare.Grid.weighted,
     `Multi.Rare.Grid.reciprocal,
     `Multi.Rare.Grid.summation,
     `Multi.Rare.Grid.predict,
     `Multi.Rare.dual_step,
     `Multi.Rare.refund], [`Multi.Rare.label_exponent,
     `Multi.Rare.upper_load]),
   (`Multi.Rare.label_exponent,
    [`Multi.Rare.Cutoff.overlap,
     `Multi.Rare.Cutoff.all_z,
     `Multi.Rare.small_z,
     `Multi.Rare.hadamard,
     `Multi.Rare.logtrace,
     `Multi.Rare.change_basis], [`Multi.Rare.comparison]),
   (`Multi.Rare.upper_load,
    [`Multi.Rare.missing,
     `Multi.Rare.price_volume], [`Multi.Rare.comparison]),
   -- the results for random samples
   (`Multi.unrestricted,
    [`Multi.pressure_formula,
     `Multi.loss_below,
     `Multi.fit_above,
     `Multi.carry,
     `Multi.deltaAll_curve], [`Multi.deltaRes]),
   (`Multi.both_classes,
    [`Multi.rows_meet,
     `Multi.survey_exists,
     `Multi.few_questions], [`Multi.pressure_formula, `Multi.tree_rows]),
   (`Multi.products_miss,
    [`Multi.products_floor,
     `Multi.loss_floor,
     `Multi.no_chart,
     `Multi.slack_exists], [`Multi.pressure_formula, `Multi.tree_rows]),
   (`Multi.stable_miss,
    [`Multi.planted,
     `Multi.tree_rows,
     `Multi.tree_test,
     `Multi.no_draft,
     `Multi.loose_floor,
     `Multi.trim_exists,
     `Multi.unroll_traced,
     `Multi.share_prob], [`Multi.pressure_formula, `Simulate.questions_by_products]),
   (`Multi.either_class,
    [`Multi.stable_miss,
     `Multi.surveys_miss], [`Multi.pressure_formula]),
   (`Multi.surveys_miss,
    [`Multi.products_floor,
     `Multi.shortfall_near,
     `Simulate.questions_by_products], [`Multi.pressure_formula, `Multi.tree_rows]),
   (`Simulate.questions_by_products,
    [`Simulate.close,
     `Simulate.norm_tail,
     `Simulate.char_const,
     `Simulate.Chain.error,
     `Simulate.Setup.done,
     `Simulate.Setup.replies_right,
     `Simulate.Setup.read_eq], [`Multi.pressure_formula, `Multi.tree_rows, `Multi.deltaRes]),
   (`Multi.all_le_res,
    [`Multi.unrestricted,
     `Multi.products_meet,
     `Multi.haar_frame], [`Multi.tree_rows]),
   (`Multi.res_eq_base, [`Multi.base_le_res], [`Multi.pressure_formula]),
   (`Multi.all_cubic, [`Multi.all_ge_cube], [`Multi.pressure_formula]),
   (`Multi.res_cubic, [`Multi.mild_spread], [`Multi.pressure_formula]),
   (`Multi.res_ge_tail, [`Multi.tail], [`Multi.pressure_formula, `Multi.tree_rows]),
   (`Multi.res_le_tail, [`Multi.corr_le_tail], [`Multi.pressure_formula, `Multi.tree_rows]),
   (`Multi.all_ge_tail, [`Multi.tail], [`Multi.pressure_formula, `Multi.tree_rows]),
   (`Multi.fit_chance, [`Multi.data_prod, `Multi.square_swap, `Multi.positive_chance], [`Multi.pressure_formula]),
   (`Multi.all_le_tail,
    [`Multi.frame_moment,
     `Multi.reweight,
     `Multi.flag_small,
     `Multi.meet_paid,
     `Multi.fit_chance,
     `Multi.unrestricted,
     `Multi.pressure_formula], [`Multi.tree_rows]),
   (`Multi.all_lt_res, [`Multi.all_le_tail, `Multi.res_ge_tail], [`Multi.tree_rows])]

set_option maxHeartbeats 2000000 in
run_cmd do
  let env ← getEnv
  for (root,yes,no) in tests do
    unless env.contains root do throwError "Unknown root {root}"
    let t := routes env root
    logInfo m!"{root} reaches {t.size} project constants including itself"
    for n in yes ++ no do
      unless env.contains n do throwError "Unknown declaration {n}"
      unless t.contains n == yes.contains n do throwError "Dependency mismatch {root} -> {n}"
      match t[n]? with
      | some path => logInfo m!"    {String.intercalate " -> " (path.reverse.map fun x => x.toString)}"
      | none => logInfo m!"    NO ROUTE to {n}"
  logInfo "Proof dependency routes passed."
end Routes
