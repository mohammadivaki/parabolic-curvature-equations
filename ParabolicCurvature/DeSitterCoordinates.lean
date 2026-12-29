import ParabolicCurvature.DeSitterConcavity
import ParabolicCurvature.DeSitterGraph
import ParabolicCurvature.CurvedBarriers
import ParabolicCurvature.CurvedEvolve

/-! # Radial coordinates for the prescribed power in de Sitter space

The geometric data identify the operator on arbitrary admissible
graphs. The coordinate changes concern smooth immersions and the
principal frames used in the evolution equations. -/
noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature

open Real Evolution
open RoundSphere (pole equator)

variable {n : ℕ} {a b : ℝ} {F : (Fin n → ℝ) → ℝ}

namespace Analysis
namespace RadialEquation

variable {R : RadialEquation F .deSitterPower} {ψ : Ambient (n+1) → ℝ} {c q : ℝ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

open Polar
open HyperbolicMotion (point)

variable {P U : Type} [TopologicalSpace P] [CompactSpace P]
    [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Express the second derivatives of any admissible radial graph in
the annulus in terms of its principal frame and curvatures. -/
structure GraphJets (R : RadialEquation F .deSitterPower) (a b : ℝ)
    (P : Type) [TopologicalSpace P] where
  jet : P × (Fin n → ℝ) → Point n
  continuous : ContinuousOn jet (univ ×ˢ gammaPlus n)
  inside : MapsTo jet (univ ×ˢ gammaPlus n) R.Ω
  coordinates : ∀ s : Ambient n → ℝ, Newton.Smooth s →
    (∀ x : Directions n, s x.val ∈ Icc a b) →
    (∀ x : Directions n, data s x.val ∈ R.Ω) →
    ∀ x : Directions n, ∃ p, jet (p,R.κ (data s x.val)) = data s x.val

/-- Only the coordinates of a given smooth motion are required here.
No assertion of existence or regularity of a solution is included. -/
def PowerFrames (R : RadialEquation F .deSitterPower) (ψ : Ambient (n+1) → ℝ)
    (q a b c : ℝ) (U : Type) [NormedAddCommGroup U] [NormedSpace ℝ U] : Prop :=
  Frames (deSitterPower n a b) R U (fun _ S => S.PowerMotion ψ q a b c)

structure PowerCoordinates (R : RadialEquation F .deSitterPower) (ψ : Ambient (n+1) → ℝ)
    (q a b c : ℝ) (P U : Type) [TopologicalSpace P]
    [NormedAddCommGroup U] [NormedSpace ℝ U] where
  critical : R.PowerGeometry ψ q a b c
  matrices : R.PowerMatrices
  jets : R.GraphJets a b P
  tilt : (deSitterPower n a b).Tilt R
  principal : (deSitterPower n a b).Principal R
  datum : ∀ s : Ambient n → ℝ, Newton.Smooth s → ∀ x : Directions n, data s x.val ∈ R.Ω →
    s x.val ∈ Icc a b → R.f (data s x.val) =
      c * (cosh (s x.val) / R.v (data s x.val)) ^ (1-q) * ψ ((deSitterPower n a b).normal s x.val)
  frames : R.PowerFrames ψ q a b c U

namespace PowerCoordinates

variable (H : R.PowerCoordinates ψ q a b c P U)
include H

def primal (hF : Assumption39 F) : R.Primal a b P where
  concave := H.matrices.concave hF
  jet := H.jets.jet
  continuous := H.jets.continuous
  inside := H.jets.inside
  coordinates := by
    intro T _ u h hr t ht x
    have hh := Ico_subset_Icc_self ht
    exact H.jets.coordinates _ (h.2.smooth hh) (hr t hh) (fun y => (h.2.eqn t hh y).1) x

omit [CompactSpace P] in
theorem charts : R.Charts a b U (fun _ S => S.PowerMotion ψ q a b c) :=
  Frames.charts H.frames H.tilt

omit [CompactSpace P] in
theorem stationary (ha : 0 < a) {s : Ambient n → ℝ} (h : R.Solution a b s) :
    ∃ M : DeSitterSurface n, (∀ x : Directions n, M.X x.val ∈ DeSitterMotion.annulus n a b) ∧
      ∀ x : Directions n, F (M.κ x) = c * (M.s x) ^ (1-q) * ψ (M.ν x.val) := by
  let M := deSitterSurface (m:=.deSitterPower) rfl ha h H.tilt H.principal
  refine ⟨M,fun x => lorentzian_annulus (m:=.deSitterPower) rfl a b s x (h.height x),?_⟩
  intro x
  have hs : M.s x = cosh (s x.val) / R.v (data s x.val) := by
    rw [M.support]
    have he := lorentzian_support (m:=.deSitterPower) rfl a b s x
    rw [div_eq_mul_inv,← Geometry.At.tilt_eq H.tilt h.smooth (h.admissible x) (h.height x)]
    exact he
  rw [hs]
  exact (h.equation x).trans (H.datum s h.smooth x (h.admissible x) (h.height x))

theorem solve (hF : Assumption39 F) (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    (hq : q < 0) (h : HyperbolicTest ψ q)
    (hl : ∀ u : Directions n, c * cosh a ^ (1-q) * ψ (point a u.val) < n * tanh a)
    (hu : ∀ u : Directions n, n * tanh b < c * cosh b ^ (1-q) * ψ (point b u.val)) :
    ∃ M : DeSitterSurface n, (∀ x : Directions n, M.X x.val ∈ DeSitterMotion.annulus n a b) ∧
      ∀ x : Directions n, F (M.κ x) = c * (M.s x) ^ (1-q) * ψ (M.ν x.val) := by
  have B := barriers_power hF.toAssumption31i ha hab hl hu H.critical
  obtain ⟨_,_,ht⟩ := continuation_power_concave hF ha hab hc hq h hl B (H.primal hF) H.charts
  exact H.stationary ha ht.stationary

end PowerCoordinates

end RadialEquation
end Analysis
end ParabolicCurvature
