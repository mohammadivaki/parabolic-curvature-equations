import ParabolicCurvature.CurvedBarriers
import ParabolicCurvature.HyperbolicSurface

/-! # The two Lorentz model cases of Theorem 3.2 -/

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis
open Polar ParabolicCurvature.Evolution RoundSphere Real

variable {n : ℕ} {a b q : ℝ} {F : (Fin n → ℝ) → ℝ}
    {s : Ambient n → ℝ} {R : RadialEquation F .riemannian}
     {x : Directions n}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000


variable {U P : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [TopologicalSpace P] [CompactSpace P]

/-- Radial coordinates for the reciprocal equation. -/
structure HyperbolicConstruction {f : HyperbolicDatum n} (U P : Type)
    [NormedAddCommGroup U] [NormedSpace ℝ U] [TopologicalSpace P]
    (hF : Assumption31i F) (hp : HyperbolicData F f a b) where
  R : RadialEquation F .riemannian
  critical : R.HyperbolicGeometry f a b
  tilt : (hyperbolic n hp.inner b).Tilt R
  principal : (hyperbolic n hp.inner b).Principal R
  datum : ∀ s : Ambient n → ℝ, Newton.Smooth s → ∀ x : Directions n,
    data s x.val ∈ R.Ω → s x.val ∈ Icc a b →
    let Z := hyperbolic n hp.inner b
    R.f (data s x.val) =
      f (sinh (s x.val) * (Z.tilt s x.val)⁻¹,Z.graph s x.val,Z.normal s x.val)
  polar : R.Duality a b P
  frames : Frames (hyperbolic n hp.inner b) R U (fun _ S =>
    S.Curved (HyperbolicMotion.region hp) (HyperbolicMotion.prescribed f) ∧
    S.Starts (HyperbolicMotion.initial hp hF))

theorem theorem_3_2_hyperbolic {f : HyperbolicDatum n}
    (hF : Assumption31i F) (hi : Assumption31ii F)
    (hp : HyperbolicData F f a b) (J : HyperbolicConstruction U P hF hp) :
    ∃ u s, EvolutionResult (hyperbolic n hp.inner b) J.R u s ∧
      ∃ M : HyperbolicSurface n,
        M.X = (hyperbolic n hp.inner b).graph s ∧
        M.ν = (hyperbolic n hp.inner b).normal s ∧
        (∀ x : Directions n, M.X x.val ∈ HyperbolicMotion.annulus n a b) ∧
        ∀ x, F (M.κ x) = f (M.s x,M.X x.val,M.ν x.val) := by
  have B := RadialEquation.barriers_hyperbolic hF hp J.critical
  obtain ⟨u,s,H⟩ := RadialEquation.continuation_hyperbolic hF hi hp B J.polar
    (J.frames.charts J.tilt)
  have h := H.stationary
  let M := hyperbolicSurface hp.inner h J.tilt J.principal
  refine ⟨u,s,evolve H J.tilt,M,rfl,rfl,fun x =>
    hyperbolic_annulus hp.inner b s x (h.height x),?_⟩
  intro x
  have he : M.s x = sinh (s x.val) * ((hyperbolic n hp.inner b).tilt s x.val)⁻¹ :=
    hyperbolic_support hp.inner b s x
  rw [he]
  exact (h.equation x).trans (J.datum s h.smooth x (h.admissible x) (h.height x))

structure DeSitterConstruction {f : DeSitterDatum n} (U P : Type)
    [NormedAddCommGroup U] [NormedSpace ℝ U] [TopologicalSpace P]
    (hp : DeSitterData F f a b) where
  R : RadialEquation F .deSitter
  critical : R.DeSitterGeometry f a b
  tilt : (deSitter n a b).Tilt R
  principal : (deSitter n a b).Principal R
  datum : ∀ s : Ambient n → ℝ, Newton.Smooth s → ∀ x : Directions n,
    data s x.val ∈ R.Ω → s x.val ∈ Icc a b →
    let Z := deSitter n a b
    R.f (data s x.val) =
      f (cosh (s x.val) * (Z.tilt s x.val)⁻¹,Z.graph s x.val,Z.normal s x.val)
  polar : R.Duality a b P
  frames : Frames (deSitter n a b) R U (fun _ S =>
    S.DeSitterReciprocal a b (DeSitterMotion.prescribed f) ∧ S.StartsOuter b)

theorem theorem_3_2_deSitter {f : DeSitterDatum n}
    (hF : Assumption31i F) (hi : Assumption31iv F)
    (hp : DeSitterData F f a b) (J : DeSitterConstruction U P hp) :
    ∃ u s, EvolutionResult (deSitter n a b) J.R u s ∧
      ∃ M : DeSitterSurface n,
        M.X = (deSitter n a b).graph s ∧
        M.ν = (deSitter n a b).normal s ∧
        (∀ x : Directions n, M.X x.val ∈ DeSitterMotion.annulus n a b) ∧
        ∀ x, F (M.κ x) = f (M.s x,M.X x.val,M.ν x.val) := by
  have B := RadialEquation.barriers_deSitter hF hp J.critical
  obtain ⟨u,s,H⟩ := RadialEquation.continuation_deSitter hF hi hp B J.polar
    (J.frames.charts J.tilt)
  have h := H.stationary
  let M := deSitterSurface (m:=.deSitter) rfl hp.inner h J.tilt J.principal
  refine ⟨u,s,evolve H J.tilt,M,rfl,rfl,fun x =>
    lorentzian_annulus (m:=.deSitter) rfl a b s x (h.height x),?_⟩
  intro x
  have he : M.s x = cosh (s x.val) * ((deSitter n a b).tilt s x.val)⁻¹ :=
    (M.support x).trans (lorentzian_support (m:=.deSitter) rfl a b s x)
  rw [he]
  exact (h.equation x).trans (J.datum s h.smooth x (h.admissible x) (h.height x))

end ParabolicCurvature.Analysis
