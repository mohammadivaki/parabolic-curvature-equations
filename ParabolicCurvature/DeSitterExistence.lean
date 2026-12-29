import ParabolicCurvature.DeSitterCoordinates

/-! # Theorem 3.16 from the radial coordinate representation

Choose the two barriers and the constant c first. For the resulting
annulus the radial operator is concave in the Hessian variables.
The curvature bounds of Section 5.3 then give continuation and a smooth
stationary radial graph. -/
noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature

open Real Evolution
open RoundSphere (pole equator)

variable {n : ℕ} {a b : ℝ} {F : (Fin n → ℝ) → ℝ}

open Analysis
open Evolution.HyperbolicMotion (point)

variable {ψ : Ambient (n+1) → ℝ} {q c : ℝ}

/-- A radial equation with the geometric coordinate representations of
its jet, normal, principal curvatures, and moving principal frames. -/
structure DeSitterPowerModel (F : (Fin n → ℝ) → ℝ)
    (ψ : Ambient (n+1) → ℝ) (q a b c : ℝ) where
  R : RadialEquation F .deSitterPower
  P : Type
  U : Type
  [top : TopologicalSpace P]
  [compact : CompactSpace P]
  [group : NormedAddCommGroup U]
  [space : NormedSpace ℝ U]
  coordinates : R.PowerCoordinates ψ q a b c P U

/-- The factor and the outer radius are chosen from the spherical
barrier inequalities before constructing the radial equation. -/
theorem theorem_3_16_barriers (hF : Assumption39 F) (ha : 0 < a) (hq : q < 0)
    (h : HyperbolicTest ψ q) :
    ∃ b c : ℝ, a < b ∧ 0 < c ∧
      (∀ u : Directions n, c * cosh a ^ (1-q) * ψ (point a u.val) < n * tanh a) ∧
      (∀ u : Directions n, n * tanh b < c * cosh b ^ (1-q) * ψ (point b u.val)) ∧
      Slab.PowerBounds F ψ q a b c ∧
      ∀ _ : DeSitterPowerModel F ψ q a b c,
        ∃ M : DeSitterSurface n, (∀ x : Directions n, M.X x.val ∈ DeSitterMotion.annulus n a b) ∧
          ∀ x : Directions n, F (M.κ x) = c * (M.s x) ^ (1-q) * ψ (M.ν x.val) := by
  obtain ⟨b,c,hab,hc,hl,hu,B⟩ := Slab.round_estimate_3_16 hF ha hq h
  refine ⟨b,c,hab,hc,hl,hu,B,?_⟩
  intro D
  let := D.top
  let := D.compact
  let := D.group
  let := D.space
  exact D.coordinates.solve hF ha hab hc hq h hl hu

/-- Theorem 3.16 for a prescribed function admitting the radial
coordinate representation on the annulus between the two barriers. -/
theorem theorem_3_16_of_radial (hF : Assumption39 F) (ha : 0 < a) (hq : q < 0)
    (h : HyperbolicTest ψ q)
    (model : ∀ b c : ℝ, a < b → 0 < c →
      (∀ u : Directions n, c * cosh a ^ (1-q) * ψ (point a u.val) < n * tanh a) →
      (∀ u : Directions n, n * tanh b < c * cosh b ^ (1-q) * ψ (point b u.val)) →
      Nonempty (DeSitterPowerModel F ψ q a b c)) :
    ∃ c : ℝ, 0 < c ∧ ∃ M : DeSitterSurface n,
      ∀ x : Directions n, F (M.κ x) = c * (M.s x) ^ (1-q) * ψ (M.ν x.val) := by
  obtain ⟨b,c,hab,hc,hl,hu,_,solve⟩ := theorem_3_16_barriers hF ha hq h
  obtain ⟨D⟩ := model b c hab hc hl hu
  obtain ⟨M,_,he⟩ := solve D
  exact ⟨c,hc,M,he⟩

end ParabolicCurvature
