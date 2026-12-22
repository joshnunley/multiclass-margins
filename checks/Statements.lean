import All
/-! The main results as Lean states them, with the axioms behind each one. Hypotheses that stand for results
proved on paper only are the definitions `PressureTheorem` and `Confinement`. -/
set_option linter.hashCommand false

-- the setting
#print Multi.Simplex
#print Multi.Simplex.cone
#print Multi.base
#print Multi.deltaAll
#print Multi.deltaRes
#check @Multi.deltaAll_eq
#check @Multi.deltaRes_eq
#print Multi.shortfall
#print Multi.fitsBy
#print Multi.dataLaw
#print Multi.Survey
#print Multi.Confined
#print Multi.tail

-- hypotheses that are not proved here
#print Multi.PressureFormula
#print Multi.PressureTheorem
#print Multi.Confinement

-- the thresholds
#check @Multi.simplex_exists
#print axioms Multi.simplex_exists
#check @Projection.Law.systems_exist
#print axioms Projection.Law.systems_exist
#check @Multi.paths_exist
#print axioms Multi.paths_exist
#check @Multi.deltaAll_eq
#print axioms Multi.deltaAll_eq
#check @Multi.deltaRes_eq
#print axioms Multi.deltaRes_eq
#check @Multi.deltaAll_curve
#print axioms Multi.deltaAll_curve
#check @Multi.deltaRes_curve
#print axioms Multi.deltaRes_curve
#check @Multi.base_le_all
#print axioms Multi.base_le_all
#check @Multi.base_le_res
#print axioms Multi.base_le_res
#check @Multi.res_eq_base
#print axioms Multi.res_eq_base
#check @Multi.all_gt_base
#print axioms Multi.all_gt_base
#check @Multi.all_ge_cube
#print axioms Multi.all_ge_cube
#check @Multi.all_cubic
#print axioms Multi.all_cubic
#check @Multi.res_cubic
#print axioms Multi.res_cubic

-- Theorem 1, unrestricted choice
#check @Multi.unrestricted
#print axioms Multi.unrestricted
#check @Multi.all_le_res
#print axioms Multi.all_le_res
#check @Multi.all_eq_base
#print axioms Multi.all_eq_base
#check @Multi.thresholds
#print axioms Multi.thresholds

-- Theorem 1, restricted choice
#check @Multi.products_meet
#print axioms Multi.products_meet
#check @Multi.both_classes
#print axioms Multi.both_classes
#check @Multi.products_floor
#print axioms Multi.products_floor
#check @Multi.products_miss
#print axioms Multi.products_miss
#check @Simulate.questions_by_products
#print axioms Simulate.questions_by_products
#check @Multi.survey_by_products
#print axioms Multi.survey_by_products
#check @Multi.surveys_floor
#print axioms Multi.surveys_floor
#check @Multi.surveys_miss
#print axioms Multi.surveys_miss
#check @Multi.region_floor
#print axioms Multi.region_floor
#check @Multi.stable_miss
#print axioms Multi.stable_miss
#check @Multi.either_class
#print axioms Multi.either_class

-- Theorem 2
#check @Multi.res_le_tail
#print axioms Multi.res_le_tail
#check @Multi.res_ge_tail
#print axioms Multi.res_ge_tail
#check @Multi.all_ge_tail
#print axioms Multi.all_ge_tail
#check @Multi.all_le_tail
#print axioms Multi.all_le_tail
#check @Multi.all_lt_res
#print axioms Multi.all_lt_res

-- tools
#check @Multi.haar_frame
#print axioms Multi.haar_frame
#check @Multi.survey_exists
#print axioms Multi.survey_exists
#check @Multi.flag_small
#print axioms Multi.flag_small
#check @Multi.fit_chance
#print axioms Multi.fit_chance
#check @Multi.slack_exists
#print axioms Multi.slack_exists
