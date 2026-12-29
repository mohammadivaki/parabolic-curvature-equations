import ParabolicCurvature

/-!
Run `lake build` and then `lake env lean Verify.lean` in the project directory.
The audit covers every declaration from the modules in `ParabolicCurvature`, including
private declarations. The dependency checks below are separate from the axiom audit.
-/

open Lean

private def sourceModules : IO NameSet := do
  let mut modules : NameSet := {}
  unless ← System.FilePath.pathExists "ParabolicCurvature.lean" do
    throw <| IO.userError "Run Verify.lean in the project directory."
  modules := modules.insert `ParabolicCurvature
  for path in (← System.FilePath.walkDir "ParabolicCurvature") do
    if path.extension == some "lean" then
      let stem := String.intercalate "." (path.withExtension "").components
      modules := modules.insert stem.toName
  return modules

private def isProjectModule (m : Name) : Bool :=
  (`ParabolicCurvature).isPrefixOf m

private def inProject (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some i => isProjectModule env.header.moduleNames[i.toNat]!

private def standardAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

/- Lean generates runtime implementations for recursive definitions and for
   constructor indices. The audit checks their axiom dependencies too. -/
private def isRuntimeImpl (env : Environment) (ci : ConstantInfo) : Bool := Id.run do
  let .defnInfo d := ci | return false
  if let some p := Compiler.isUnsafeRecName? d.name then
    let some original := env.find? p | return false
    return ci.isPartial && !original.isUnsafe && !original.isPartial
  let .str p "_impl" := d.name | return false
  return ci.isUnsafe && (isCtorIdxCore? env p).isSome && Compiler.getImplementedBy? env p == some d.name &&
    d.value.getUsedConstants.contains `getObjTagNat

run_cmd do
  let env ← getEnv
  let sources ← sourceModules
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  let mut modules : Nat := 0
  let mut used : NameSet := {}
  for m in env.header.moduleNames do
    unless isProjectModule m do continue
    unless sources.contains m do throwError "Imported module {m} has no source"
    let some i := env.getModuleIdx? m | throwError "Missing module {m}"
    modules := modules + 1
    for ci in env.header.moduleData[i.toNat]!.constants do
      let n := ci.name
      if let .axiomInfo _ := ci then throwError "Project axiom {n}"
      if ci.isUnsafe || ci.isPartial then
        unless isRuntimeImpl env ci do throwError "Unsafe or partial declaration {n}"
        logInfo m!"Lean generated the runtime implementation {n}."
      if ci.type.hasSorry || (ci.value? true).any Expr.hasSorry then
        throwError "Incomplete declaration {n}"
      for ax in (← collectAxioms n) do
        unless standardAxioms.contains ax do throwError "Unexpected axiom {ax} in {n}"
        used := used.insert ax
      decls := decls + 1
      if ci.isTheorem then thms := thms + 1
  unless thms > 0 do throwError "No theorems found"
  logInfo m!"Checked {decls} declarations, including {thms} theorems, in {modules} modules."
  logInfo m!"Axioms used by the library: {used.toList}"
  for m in sources do
    unless (env.getModuleIdx? m).isSome do logError m!"Source module {m} was not imported"

/- Trace bodies separately. A theorem mentioned only in the type of another
declaration does not count as a proof of an intermediate step. -/
private partial def proofTerms (env : Environment) (n : Name)
    (seen : NameSet := {}) : NameSet := Id.run do
  if seen.contains n || !inProject env n then return seen
  let some ci := env.find? n | return seen
  let mut result := seen.insert n
  if let some term := ci.value? true then
    for d in term.getUsedConstants do
      result := proofTerms env d result
  return result

/- Guard the number of binders and the heads of the explicit hypotheses.
In particular, the curved results cannot acquire a model as an extra argument. -/
private partial def theoremInputs : Expr → Nat × List Name
  | .forallE _ d b bi =>
      let (k, ds) := theoremInputs b
      (k + 1, if bi.isExplicit then (d.getAppFn.constName?.getD .anonymous) :: ds else ds)
  | _ => (0, [])

private def mainStatements : List (Name × Nat × List Name) := [
  (`ParabolicCurvature.theorem_3_2_euclidean, 8,
    [`ParabolicCurvature.Assumption31i, `ParabolicCurvature.Assumption31ii, `ParabolicCurvature.Analysis.PrescribedAnnulus]),
  (`ParabolicCurvature.theorem_3_2_sphere, 8,
    [`ParabolicCurvature.Assumption31i, `ParabolicCurvature.Assumption31iii, `ParabolicCurvature.SphericalData]),
  (`ParabolicCurvature.theorem_3_2_hyperbolic, 8,
    [`ParabolicCurvature.Assumption31i, `ParabolicCurvature.Assumption31ii, `ParabolicCurvature.HyperbolicData]),
  (`ParabolicCurvature.theorem_3_2_deSitter, 8,
    [`ParabolicCurvature.Assumption31i, `ParabolicCurvature.Assumption31iv, `ParabolicCurvature.DeSitterData]),
  (`ParabolicCurvature.corollary_3_4, 9,
    [`LE.le, `LE.le, `LT.lt, `ParabolicCurvature.PositiveSmooth, `ParabolicCurvature.positionConvex]),
  (`ParabolicCurvature.corollary_3_5_dual, 8,
    [`LE.le, `LE.le, `LT.lt, `ParabolicCurvature.PositiveSmooth]),
  (`ParabolicCurvature.corollary_3_5_lp, 8,
    [`LE.le, `LE.le, `LT.lt, `ParabolicCurvature.PositiveSmooth]),
  (`ParabolicCurvature.corollary_3_6, 8,
    [`ParabolicCurvature.Assumption31i, `ParabolicCurvature.Assumption31iii, `LT.lt, `ParabolicCurvature.PositiveSmooth]),
  (`ParabolicCurvature.theorem_3_7, 8,
    [`ParabolicCurvature.Assumption31i, `ParabolicCurvature.Assumption31ii, `LT.lt, `ParabolicCurvature.PositiveSmooth]),
  (`ParabolicCurvature.theorem_3_13, 8,
    [`ParabolicCurvature.Assumption39, `LT.lt, `ParabolicCurvature.PositiveSmooth, `Or]),
  (`ParabolicCurvature.theorem_3_16, 7,
    [`ParabolicCurvature.Assumption39, `LT.lt, `ParabolicCurvature.Evolution.HyperbolicTest])]

run_cmd do
  let env ← getEnv
  for (n, binders, heads) in mainStatements do
    let some ci := env.find? n | throwError "Missing theorem {n}"
    unless ci.isTheorem do throwError "{n} is not a theorem"
    let actual := theoremInputs ci.type
    unless actual == (binders, heads) do
      throwError "Unexpected inputs to {n} {actual}"
  logInfo m!"Checked binder counts and explicit hypotheses of {mainStatements.length} main statements."

private def proofPaths : List (Name × List Name) := [
  (`ParabolicCurvature.corollary_3_4, [
    `ParabolicCurvature.prescribed_measure,
    `ParabolicCurvature.root_annulus,
    `ParabolicCurvature.Analysis.theorem_3_2_euclidean,
    `ParabolicCurvature.Analysis.angular_extended_root,
    `ParabolicCurvature.Evolution.root_matrixSpeed]),
  (`ParabolicCurvature.corollary_3_5_dual, [
    `ParabolicCurvature.normal_measure,
    `ParabolicCurvature.prescribed_measure,
    `ParabolicCurvature.norm_power_positive,
    `ParabolicCurvature.Analysis.theorem_3_2_euclidean]),
  (`ParabolicCurvature.corollary_3_5_lp, [
    `ParabolicCurvature.normal_measure,
    `ParabolicCurvature.prescribed_measure,
    `ParabolicCurvature.norm_power_positive,
    `ParabolicCurvature.Analysis.theorem_3_2_euclidean]),
  (`ParabolicCurvature.Analysis.theorem_3_2_euclidean, [
    `ParabolicCurvature.Analysis.graph_charts,
    `ParabolicCurvature.Analysis.NormalMotion.graph_patch_of_motion,
    `ParabolicCurvature.Analysis.GraphPatch.frame,
    `ParabolicCurvature.Analysis.GraphPatch.motion_law,
    `ParabolicCurvature.Analysis.exists_patch,
    `ParabolicCurvature.Analysis.radii_continuous,
    `ParabolicCurvature.Analysis.Realization.control,
    `ParabolicCurvature.Evolution.Slab.round_estimate_3_2,
    `ParabolicCurvature.Evolution.Slab.lemma_5_2_nonpos,
    `ParabolicCurvature.Evolution.lemma_4_2,
    `ParabolicCurvature.Evolution.lemma_4_3,
    `ParabolicCurvature.Evolution.Curvature.inequality_5_1,
    `ParabolicCurvature.Analysis.radial_convergence,
    `ParabolicCurvature.Analysis.Ray.radial_time,
    `ParabolicCurvature.Analysis.Ray.radius_integral,
    `ParabolicCurvature.Analysis.Ray.stationary_from_rays,
    `ParabolicCurvature.Analysis.global_existence,
    `ParabolicCurvature.Analysis.estimates_of_compact,
    `ParabolicCurvature.Analysis.SpectralRepresents.hessian_concave]),
  (`ParabolicCurvature.Analysis.theorem_3_2_motion_of_schwarz, [
    `ParabolicCurvature.Analysis.theorem_3_2_motion_smooth,
    `ParabolicCurvature.Analysis.NormalMotion.unique,
    `ParabolicCurvature.Analysis.Ray.stationary_from_rays,
    `ParabolicCurvature.SchwarzFactorization.spectralLift]),
  (`ParabolicCurvature.Analysis.theorem_3_7_root, [
    `ParabolicCurvature.Analysis.theorem_3_7,
    `ParabolicCurvature.Evolution.Slab.round_estimate_3_7,
    `ParabolicCurvature.Analysis.Ray.stationary_from_rays]),
  (`ParabolicCurvature.Analysis.theorem_3_13_ratio, [
    `ParabolicCurvature.Analysis.theorem_3_13,
    `ParabolicCurvature.lemma_3_14,
    `ParabolicCurvature.normalizedRatio_structure,
    `ParabolicCurvature.Evolution.Slab.round_estimate_3_13,
    `ParabolicCurvature.lemma_5_3,
    `ParabolicCurvature.Analysis.Ray.stationary_from_rays,
    `ParabolicCurvature.lemma_3_14_contraction,
    `ParabolicCurvature.sum_weighted_partial,
    `ParabolicCurvature.Evolution.equation_5_6,
    `ParabolicCurvature.Evolution.top_inequality,
    `ParabolicCurvature.young_power]),
  (`ParabolicCurvature.Evolution.Slab.round_estimate_3_16, [
    `ParabolicCurvature.Evolution.HyperbolicTest.barriers,
    `ParabolicCurvature.deSitter_barriers,
    `ParabolicCurvature.Evolution.Slab.deSitter_uniform,
    `ParabolicCurvature.Evolution.Slab.estimate_3_16,
    `ParabolicCurvature.Evolution.lemma_4_1,
    `ParabolicCurvature.Evolution.lemma_4_2,
    `ParabolicCurvature.Evolution.lemma_4_3,
    `ParabolicCurvature.Evolution.logTest_max_iff,
    `ParabolicCurvature.lemma_5_3,
    `ParabolicCurvature.lemma_5_1_i_strict,
    `ParabolicCurvature.lemma_5_1_ii,
    `ParabolicCurvature.Evolution.Chart.Frame.commutation,
    `ParabolicCurvature.Evolution.Curvature.logarithmic_maximum,
    `ParabolicCurvature.Evolution.equation_5_4,
    `ParabolicCurvature.Evolution.weighted_trace,
    `ParabolicCurvature.Evolution.lemma_4_4]),
  (`ParabolicCurvature.Evolution.Slab.round_estimate_3_2_sphere, [
    `ParabolicCurvature.Evolution.Slab.lemma_5_2_sphere,
    `ParabolicCurvature.Evolution.lemma_4_2,
    `ParabolicCurvature.Evolution.lemma_4_3,
    `ParabolicCurvature.Evolution.logTest_max_iff,
    `ParabolicCurvature.lemma_5_1_i_strict,
    `ParabolicCurvature.lemma_5_1_ii,
    `ParabolicCurvature.Evolution.lemma_4_1,
    `ParabolicCurvature.Evolution.Chart.Frame.commutation,
    `ParabolicCurvature.Evolution.Curvature.logarithmic_maximum,
    `ParabolicCurvature.Evolution.equation_5_4,
    `ParabolicCurvature.Evolution.weighted_trace,
    `ParabolicCurvature.Evolution.lemma_4_4]),
  (`ParabolicCurvature.Evolution.Slab.round_estimate_3_2_hyperbolic, [
    `ParabolicCurvature.Evolution.Slab.lemma_5_2_nonpos,
    `ParabolicCurvature.Evolution.lemma_4_2,
    `ParabolicCurvature.Evolution.lemma_4_3,
    `ParabolicCurvature.Evolution.HyperbolicMotion.geodesic_hessian,
    `ParabolicCurvature.lemma_5_1_i_strict,
    `ParabolicCurvature.lemma_5_1_ii,
    `ParabolicCurvature.Evolution.lemma_4_1,
    `ParabolicCurvature.Evolution.Chart.Frame.commutation]),
  (`ParabolicCurvature.Evolution.Slab.round_estimate_3_2_deSitter, [
    `ParabolicCurvature.Evolution.Slab.lemma_5_2_deSitter,
    `ParabolicCurvature.Evolution.lemma_4_2,
    `ParabolicCurvature.Evolution.lemma_4_3,
    `ParabolicCurvature.Evolution.logTest_max_iff,
    `ParabolicCurvature.lemma_5_1_i_strict,
    `ParabolicCurvature.lemma_5_1_ii,
    `ParabolicCurvature.Evolution.lemma_4_1,
    `ParabolicCurvature.Evolution.Chart.Frame.commutation,
    `ParabolicCurvature.Evolution.Curvature.logarithmic_maximum,
    `ParabolicCurvature.Evolution.equation_5_4,
    `ParabolicCurvature.Evolution.weighted_trace,
    `ParabolicCurvature.Evolution.lemma_4_4]),
  (`ParabolicCurvature.Analysis.RadialEquation.continuation, [
    `ParabolicCurvature.Analysis.RadialEquation.estimates,
    `ParabolicCurvature.Analysis.RadialEquation.annulus,
    `ParabolicCurvature.Analysis.RadialEquation.improper_integral,
    `ParabolicCurvature.Analysis.global_existence]),
  (`ParabolicCurvature.Analysis.theorem_3_2_sphere, [
    `ParabolicCurvature.Analysis.Polar.evolve,
    `ParabolicCurvature.Analysis.Polar.Motion.unique,
    `ParabolicCurvature.Analysis.Polar.graph_limit,
    `ParabolicCurvature.Analysis.Polar.normal_limit,
    `ParabolicCurvature.Analysis.Polar.finite_motion,
    `ParabolicCurvature.Analysis.RadialEquation.continuation,
    `ParabolicCurvature.Analysis.RadialEquation.barriers_sphere,
    `ParabolicCurvature.Evolution.Slab.round_estimate_3_2_sphere,
    `ParabolicCurvature.Analysis.RadialEquation.preserved_of_charts,
    `ParabolicCurvature.Evolution.lemma_4_1,
    `ParabolicCurvature.Analysis.RadialEquation.improper_integral,
    `ParabolicCurvature.Analysis.RadialEquation.reciprocal_sign]),
  (`ParabolicCurvature.Analysis.theorem_3_2_hyperbolic, [
    `ParabolicCurvature.Analysis.Polar.evolve,
    `ParabolicCurvature.Analysis.Polar.Motion.unique,
    `ParabolicCurvature.Analysis.Polar.graph_limit,
    `ParabolicCurvature.Analysis.Polar.normal_limit,
    `ParabolicCurvature.Analysis.Polar.finite_motion,
    `ParabolicCurvature.Analysis.RadialEquation.continuation,
    `ParabolicCurvature.Analysis.RadialEquation.barriers_hyperbolic,
    `ParabolicCurvature.Evolution.Slab.round_estimate_3_2_hyperbolic,
    `ParabolicCurvature.Analysis.RadialEquation.preserved_of_charts,
    `ParabolicCurvature.Evolution.lemma_4_1,
    `ParabolicCurvature.Analysis.RadialEquation.improper_integral,
    `ParabolicCurvature.Analysis.RadialEquation.reciprocal_sign]),
  (`ParabolicCurvature.Analysis.theorem_3_2_deSitter, [
    `ParabolicCurvature.Analysis.Polar.evolve,
    `ParabolicCurvature.Analysis.Polar.Motion.unique,
    `ParabolicCurvature.Analysis.Polar.graph_limit,
    `ParabolicCurvature.Analysis.Polar.normal_limit,
    `ParabolicCurvature.Analysis.Polar.finite_motion,
    `ParabolicCurvature.Analysis.RadialEquation.continuation,
    `ParabolicCurvature.Analysis.RadialEquation.barriers_deSitter,
    `ParabolicCurvature.Evolution.Slab.round_estimate_3_2_deSitter,
    `ParabolicCurvature.Analysis.RadialEquation.preserved_of_charts,
    `ParabolicCurvature.Evolution.lemma_4_1,
    `ParabolicCurvature.Analysis.RadialEquation.improper_integral,
    `ParabolicCurvature.Analysis.RadialEquation.reciprocal_sign]),
  (`ParabolicCurvature.Analysis.corollary_3_6, [
    `ParabolicCurvature.Analysis.theorem_3_2_sphere,
    `ParabolicCurvature.sphericalPower_data,
    `ParabolicCurvature.sphere_barriers,
    `ParabolicCurvature.Analysis.SphereGraph.equation]),
  (`ParabolicCurvature.theorem_3_16_of_radial, [
    `ParabolicCurvature.theorem_3_16_barriers,
    `ParabolicCurvature.Evolution.Slab.round_estimate_3_16,
    `ParabolicCurvature.Analysis.RadialEquation.PowerCoordinates.solve,
    `ParabolicCurvature.Analysis.RadialEquation.barriers_power,
    `ParabolicCurvature.Analysis.RadialEquation.continuation_power_concave,
    `ParabolicCurvature.Analysis.Polar.finite_motion,
    `ParabolicCurvature.Analysis.Polar.deSitterSurface,
    `ParabolicCurvature.Analysis.RadialEquation.PowerMatrices.concave,
    `ParabolicCurvature.Evolution.equation_5_6,
    `ParabolicCurvature.Evolution.top_inequality,
    `ParabolicCurvature.Analysis.RadialEquation.preserved_of_charts,
    `ParabolicCurvature.Evolution.lemma_4_1,
    `ParabolicCurvature.Analysis.RadialEquation.improper_integral,
    `ParabolicCurvature.Evolution.Slab.PowerMotion.contracting,
    `ParabolicCurvature.young_power]),
  (`ParabolicCurvature.Latitude.remark_3_10, [
    `ParabolicCurvature.Latitude.meridional_test,
    `ParabolicCurvature.Latitude.power_firey,
    `ParabolicCurvature.Latitude.strong_minimum,
    `ParabolicCurvature.Latitude.square_identity,
    `ParabolicCurvature.Latitude.complete_square,
    `ParabolicCurvature.Latitude.Rotational.identity,
    `ParabolicCurvature.Latitude.moment_derivative,
    `ParabolicCurvature.Latitude.excludes_zero,
    `ParabolicCurvature.Latitude.moment_limit,
    `ParabolicCurvature.Latitude.G_limit]),
  (`ParabolicCurvature.symmetric_factorization, [
    `ParabolicCurvature.Invariants.global_factor,
    `ParabolicCurvature.Invariants.compact_factor,
    `ParabolicCurvature.Invariants.inversion,
    `ParabolicCurvature.Invariants.estimate,
    `ParabolicCurvature.Invariants.approx,
    `ParabolicCurvature.Invariants.tail,
    `ParabolicCurvature.Invariants.extend,
    `ParabolicCurvature.Invariants.roots_bound]),
  (`ParabolicCurvature.theorem_3_2_euclidean, [
    `ParabolicCurvature.symmetric_factorization,
    `ParabolicCurvature.Analysis.PrescribedAnnulus.reciprocal,
    `ParabolicCurvature.Analysis.theorem_3_2_motion_of_lift,
    `ParabolicCurvature.Analysis.NormalMotion.unique,
    `ParabolicCurvature.Analysis.Ray.stationary_from_rays,
    `ParabolicCurvature.Evolution.Slab.round_estimate_3_2,
    `ParabolicCurvature.Analysis.first_order_flat,
    `ParabolicCurvature.lemma_5_1_i_weighted,
    `ParabolicCurvature.lemma_5_1_ii,
    `ParabolicCurvature.Evolution.Slab.expanding,
    `ParabolicCurvature.Evolution.lemma_4_1,
    `ParabolicCurvature.Evolution.lemma_4_2,
    `ParabolicCurvature.Evolution.Chart.Frame.commutation,
    `ParabolicCurvature.Analysis.Ray.normal_integral,
    `ParabolicCurvature.Analysis.Ray.radius_integral]),
  (`ParabolicCurvature.theorem_3_7, [
    `ParabolicCurvature.symmetric_factorization,
    `ParabolicCurvature.Analysis.theorem_3_7,
    `ParabolicCurvature.Evolution.Slab.round_estimate_3_7,
    `ParabolicCurvature.Analysis.Ray.stationary_from_rays,
    `ParabolicCurvature.Analysis.first_order_flat,
    `ParabolicCurvature.lemma_5_1_i_weighted,
    `ParabolicCurvature.lemma_5_1_ii,
    `ParabolicCurvature.Evolution.Slab.expanding,
    `ParabolicCurvature.Evolution.lemma_4_1,
    `ParabolicCurvature.Evolution.lemma_4_2,
    `ParabolicCurvature.Evolution.Chart.Frame.commutation,
    `ParabolicCurvature.Analysis.Ray.normal_integral,
    `ParabolicCurvature.Analysis.Ray.radius_integral]),
  (`ParabolicCurvature.theorem_3_13, [
    `ParabolicCurvature.symmetric_factorization,
    `ParabolicCurvature.Analysis.theorem_3_13,
    `ParabolicCurvature.Evolution.Slab.round_estimate_3_13,
    `ParabolicCurvature.lemma_5_3,
    `ParabolicCurvature.Analysis.Ray.stationary_from_rays,
    `ParabolicCurvature.Analysis.first_order_flat,
    `ParabolicCurvature.lemma_5_1_i_weighted,
    `ParabolicCurvature.lemma_5_1_ii,
    `ParabolicCurvature.Evolution.Slab.expanding,
    `ParabolicCurvature.Evolution.lemma_4_1,
    `ParabolicCurvature.Evolution.lemma_4_2,
    `ParabolicCurvature.Evolution.Chart.Frame.commutation,
    `ParabolicCurvature.Evolution.equation_5_6,
    `ParabolicCurvature.Evolution.top_inequality,
    `ParabolicCurvature.young_power,
    `ParabolicCurvature.Analysis.Ray.normal_integral,
    `ParabolicCurvature.Analysis.Ray.radius_integral]),
  (`ParabolicCurvature.Evolution.lemma_4_2, [
    `ParabolicCurvature.Evolution.Chart.Frame.codazzi_derivative,
    `ParabolicCurvature.Evolution.Chart.Frame.ricci_commute,
    `ParabolicCurvature.Evolution.Chart.Frame.gauss_curvature,
    `ParabolicCurvature.Evolution.Chart.Frame.commutation,
    `ParabolicCurvature.Evolution.shape_equation]),
  (`ParabolicCurvature.lemma_3_14, [
    `ParabolicCurvature.lemma_3_14_contraction,
    `ParabolicCurvature.scaled_term_nonneg,
    `ParabolicCurvature.scaled_sum_bound,
    `ParabolicCurvature.sum_weighted_partial,
    `ParabolicCurvature.quotient_comparison,
    `ParabolicCurvature.sigma_iterate,
    `ParabolicCurvature.sigma_step_count]),
  (`ParabolicCurvature.Latitude.Rotational.G_pole_limits, [
    `ParabolicCurvature.Latitude.Rotational.G_limit_south,
    `ParabolicCurvature.Latitude.Rotational.moment_limit_south,
    `ParabolicCurvature.Latitude.Rotational.moment_south,
    `ParabolicCurvature.Latitude.Rotational.moment_value_band,
    `ParabolicCurvature.Latitude.G_limit]),
  (`ParabolicCurvature.Latitude.Rotational.firey_ii, [
    `ParabolicCurvature.Latitude.Rotational.moment_south,
    `ParabolicCurvature.Latitude.moment_derivative]),
  (`ParabolicCurvature.Evolution.equation_5_6, [
    `ParabolicCurvature.Evolution.lemma_4_2,
    `ParabolicCurvature.Evolution.Power.hessian_blocks,
    `ParabolicCurvature.Evolution.Datum.hess_blocks]),
  (`ParabolicCurvature.lemma_5_1_i, [
    `ParabolicCurvature.WarpedGraph.riemannian,
    `ParabolicCurvature.WarpedGraph.lorentzian]),
  (`ParabolicCurvature.lemma_5_3, [
    `ParabolicCurvature.young_mixed,
    `ParabolicCurvature.young_power,
    `ParabolicCurvature.power_DD,
    `ParabolicCurvature.rpow_DD]),
  (`ParabolicCurvature.theorem_3_16, [
    `ParabolicCurvature.theorem_3_16_of_radial,
    `ParabolicCurvature.deSitterPowerModel,
    `ParabolicCurvature.Analysis.Polar.power_source,
    `ParabolicCurvature.Analysis.Polar.power_matrices,
    `ParabolicCurvature.Analysis.Polar.cosh_tilt_bound,
    `ParabolicCurvature.Analysis.Polar.radial_parabolic,
    `ParabolicCurvature.Analysis.Polar.radial_principal,
    `ParabolicCurvature.Analysis.Polar.Quadric.second_form,
    `ParabolicCurvature.Analysis.Polar.graphJets,
    `ParabolicCurvature.Analysis.Polar.frames_deSitterPower,
    `ParabolicCurvature.Analysis.RadialEquation.PowerCoordinates.solve]),
  (`ParabolicCurvature.theorem_3_2_sphere, [
    `ParabolicCurvature.Analysis.theorem_3_2_sphere,
    `ParabolicCurvature.Analysis.Polar.FullDual.sphere,
    `ParabolicCurvature.Analysis.Polar.full_dual,
    `ParabolicCurvature.Analysis.Polar.radial_duality,
    `ParabolicCurvature.Analysis.Polar.radial_parabolic,
    `ParabolicCurvature.Analysis.Polar.radial_principal,
    `ParabolicCurvature.Analysis.Polar.Quadric.second_form,
    `ParabolicCurvature.Analysis.Polar.Projective.flow,
    `ParabolicCurvature.Analysis.Polar.ratio_form,
    `ParabolicCurvature.Analysis.Polar.ratio_strict,
    `ParabolicCurvature.Analysis.Polar.dual_parabolic,
    `ParabolicCurvature.Analysis.Polar.dual_concave,
    `ParabolicCurvature.Analysis.Polar.dual_evaluate,
    `ParabolicCurvature.Analysis.Polar.inverse_regular,
    `ParabolicCurvature.Analysis.Polar.inverse_concavity,
    `ParabolicCurvature.Analysis.Polar.exists_bounds,
    `ParabolicCurvature.Analysis.Polar.Recovery.recover_jets,
    `ParabolicCurvature.Analysis.Polar.frames_sphere,
    `ParabolicCurvature.Analysis.Polar.Strip.sphere_representative,
    `ParabolicCurvature.Analysis.RadialEquation.estimates,
    `ParabolicCurvature.Analysis.Polar.Motion.unique,
    `ParabolicCurvature.Evolution.lemma_4_1,
    `ParabolicCurvature.Analysis.Polar.EvolutionResult.with_labels,
    `ParabolicCurvature.Analysis.Polar.EvolutionResult.unique_initial_embedding_finite,
    `ParabolicCurvature.Analysis.Polar.Motion.original_limit,
    `ParabolicCurvature.Analysis.Polar.Motion.speed,
    `ParabolicCurvature.Analysis.Polar.Motion.flow_normalized,
    `ParabolicCurvature.Analysis.Polar.Motion.label_embedding,
    `ParabolicCurvature.Analysis.Polar.Motion.separate,
    `ParabolicCurvature.Analysis.Polar.Motion.conformal_motion]),
  (`ParabolicCurvature.theorem_3_2_hyperbolic, [
    `ParabolicCurvature.Analysis.theorem_3_2_hyperbolic,
    `ParabolicCurvature.Analysis.Polar.FullDual.hyperbolic_case,
    `ParabolicCurvature.Analysis.Polar.full_dual,
    `ParabolicCurvature.Analysis.Polar.radial_duality,
    `ParabolicCurvature.Analysis.Polar.radial_parabolic,
    `ParabolicCurvature.Analysis.Polar.radial_principal,
    `ParabolicCurvature.Analysis.Polar.Quadric.second_form,
    `ParabolicCurvature.Analysis.Polar.Projective.flow,
    `ParabolicCurvature.Analysis.Polar.ratio_form,
    `ParabolicCurvature.Analysis.Polar.ratio_strict,
    `ParabolicCurvature.Analysis.Polar.dual_parabolic,
    `ParabolicCurvature.Analysis.Polar.dual_concave,
    `ParabolicCurvature.Analysis.Polar.dual_evaluate,
    `ParabolicCurvature.Analysis.Polar.inverse_regular,
    `ParabolicCurvature.Analysis.Polar.inverse_concavity,
    `ParabolicCurvature.Analysis.Polar.exists_bounds,
    `ParabolicCurvature.Analysis.Polar.Recovery.recover_jets,
    `ParabolicCurvature.Analysis.Polar.frames_hyperbolic,
    `ParabolicCurvature.Analysis.Polar.Strip.hyperbolic_representative,
    `ParabolicCurvature.Analysis.RadialEquation.estimates,
    `ParabolicCurvature.Analysis.Polar.Motion.unique,
    `ParabolicCurvature.Evolution.lemma_4_1,
    `ParabolicCurvature.Analysis.Polar.EvolutionResult.with_labels,
    `ParabolicCurvature.Analysis.Polar.EvolutionResult.unique_initial_embedding_finite,
    `ParabolicCurvature.Analysis.Polar.Motion.original_limit,
    `ParabolicCurvature.Analysis.Polar.Motion.speed,
    `ParabolicCurvature.Analysis.Polar.Motion.flow_normalized,
    `ParabolicCurvature.Analysis.Polar.Motion.label_embedding,
    `ParabolicCurvature.Analysis.Polar.Motion.separate,
    `ParabolicCurvature.Analysis.Polar.Motion.conformal_motion]),
  (`ParabolicCurvature.theorem_3_2_deSitter, [
    `ParabolicCurvature.Analysis.theorem_3_2_deSitter,
    `ParabolicCurvature.Analysis.Polar.FullDual.deSitter_case,
    `ParabolicCurvature.Analysis.Polar.full_dual,
    `ParabolicCurvature.Analysis.Polar.radial_duality,
    `ParabolicCurvature.Analysis.Polar.radial_parabolic,
    `ParabolicCurvature.Analysis.Polar.radial_principal,
    `ParabolicCurvature.Analysis.Polar.Quadric.second_form,
    `ParabolicCurvature.Analysis.Polar.Projective.flow,
    `ParabolicCurvature.Analysis.Polar.ratio_form,
    `ParabolicCurvature.Analysis.Polar.ratio_strict,
    `ParabolicCurvature.Analysis.Polar.dual_parabolic,
    `ParabolicCurvature.Analysis.Polar.dual_concave,
    `ParabolicCurvature.Analysis.Polar.dual_evaluate,
    `ParabolicCurvature.Analysis.Polar.inverse_regular,
    `ParabolicCurvature.Analysis.Polar.inverse_concavity,
    `ParabolicCurvature.Analysis.Polar.exists_bounds,
    `ParabolicCurvature.Analysis.Polar.Recovery.recover_jets,
    `ParabolicCurvature.Analysis.Polar.frames_deSitter,
    `ParabolicCurvature.Analysis.Polar.Strip.deSitter_representative,
    `ParabolicCurvature.Analysis.RadialEquation.estimates,
    `ParabolicCurvature.Analysis.Polar.Motion.unique,
    `ParabolicCurvature.Evolution.lemma_4_1,
    `ParabolicCurvature.Analysis.Polar.EvolutionResult.with_labels,
    `ParabolicCurvature.Analysis.Polar.EvolutionResult.unique_initial_embedding_finite,
    `ParabolicCurvature.Analysis.Polar.Motion.original_limit,
    `ParabolicCurvature.Analysis.Polar.Motion.speed,
    `ParabolicCurvature.Analysis.Polar.Motion.flow_normalized,
    `ParabolicCurvature.Analysis.Polar.Motion.label_embedding,
    `ParabolicCurvature.Analysis.Polar.Motion.separate,
    `ParabolicCurvature.Analysis.Polar.Motion.conformal_motion]),
  (`ParabolicCurvature.corollary_3_6, [
    `ParabolicCurvature.theorem_3_2_sphere,
    `ParabolicCurvature.Analysis.Polar.FullDual.sphere,
    `ParabolicCurvature.Analysis.Polar.full_dual,
    `ParabolicCurvature.Analysis.Polar.Strip.sphere_representative,
    `ParabolicCurvature.Analysis.theorem_3_2_sphere,
    `ParabolicCurvature.sphericalPower_data])]

run_cmd do
  let env ← getEnv
  for (target, paths) in proofPaths do
    let proof := proofTerms env target
    for intermediate in paths do
      unless proof.contains intermediate do
        logError m!"Missing proof dependency {intermediate} in {target}"
    if proof.contains `ParabolicCurvature.Analysis.Flow.sign_before then
      logError m!"The proof of {target} uses the scalar speed argument."
    logInfo m!"Checked {paths.length} proof dependencies of {target}."

#print axioms ParabolicCurvature.corollary_3_4
#print axioms ParabolicCurvature.corollary_3_5_dual
#print axioms ParabolicCurvature.corollary_3_5_lp
#print axioms ParabolicCurvature.Analysis.theorem_3_2_euclidean
#print axioms ParabolicCurvature.Analysis.theorem_3_2_motion_of_schwarz
#print axioms ParabolicCurvature.Analysis.theorem_3_7_root
#print axioms ParabolicCurvature.Analysis.theorem_3_13_ratio
#print axioms ParabolicCurvature.Evolution.Slab.round_estimate_3_16
#print axioms ParabolicCurvature.Evolution.Slab.round_estimate_3_2_sphere
#print axioms ParabolicCurvature.Evolution.Slab.round_estimate_3_2_hyperbolic
#print axioms ParabolicCurvature.Evolution.Slab.round_estimate_3_2_deSitter
#print axioms ParabolicCurvature.Analysis.RadialEquation.continuation
#print axioms ParabolicCurvature.Analysis.theorem_3_2_sphere
#print axioms ParabolicCurvature.Analysis.theorem_3_2_hyperbolic
#print axioms ParabolicCurvature.Analysis.theorem_3_2_deSitter
#print axioms ParabolicCurvature.Analysis.corollary_3_6
#print axioms ParabolicCurvature.theorem_3_16_of_radial
#print axioms ParabolicCurvature.Latitude.remark_3_10
#print axioms ParabolicCurvature.symmetric_factorization
#print axioms ParabolicCurvature.theorem_3_2_euclidean
#print axioms ParabolicCurvature.theorem_3_7
#print axioms ParabolicCurvature.theorem_3_13
#print axioms ParabolicCurvature.Evolution.lemma_4_2
#print axioms ParabolicCurvature.lemma_3_14
#print axioms ParabolicCurvature.Latitude.Rotational.G_pole_limits
#print axioms ParabolicCurvature.Latitude.Rotational.firey_ii
#print axioms ParabolicCurvature.Evolution.equation_5_6
#print axioms ParabolicCurvature.lemma_5_1_i
#print axioms ParabolicCurvature.lemma_5_3
#print axioms ParabolicCurvature.theorem_3_16
#print axioms ParabolicCurvature.theorem_3_2_sphere
#print axioms ParabolicCurvature.theorem_3_2_hyperbolic
#print axioms ParabolicCurvature.theorem_3_2_deSitter
#print axioms ParabolicCurvature.corollary_3_6
