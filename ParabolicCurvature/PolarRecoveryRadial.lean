import ParabolicCurvature.PolarRecoveryInput
import ParabolicCurvature.CurvedQuadrics

/-! # Derivatives of the radial function from the dual support function -/

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis.Polar

open InnerProductSpace Real RoundSphere ParabolicCurvature.Evolution

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

variable {n : ℕ} {a b : ℝ} {m : CurvedLaw} {s : Ambient n → ℝ}
    {x : Directions n} {Z : Geometry n m a b} {h k : Ambient n}

namespace Recovery

open RadialEquation

variable {P : Type} [TopologicalSpace P] {S : Set P} {χ : ℝ → ℝ}
    {q : Jet (Ambient n)}

/-- Position in the dual support parametrization, for a support function
extended homogeneously with degree zero. -/
def position (q : Jet (Ambient n)) : Ambient n :=
  q.2.1 • angle q.1 + ‖q.1‖ • Newton.raise q.2.2

def direction (q : Jet (Ambient n)) : Ambient n := ‖q.1‖ • angle (position q)

def height (χ : ℝ → ℝ) (q : Jet (Ambient n)) : ℝ := χ (‖position q‖⁻¹)

theorem position_smooth (hy : q.1 ≠ 0) : ContDiffAt ℝ ∞ position q := by
  have ha : ContDiffAt ℝ ∞ (fun q : Jet (Ambient n) => angle q.1) q :=
    (angle_smooth hy).comp (f:=Prod.fst) q contDiffAt_fst
  have hb : ContDiffAt ℝ ∞ (fun q : Jet (Ambient n) => Newton.raise q.2.2) q := by
    simp_rw [← Short.raiseL_apply]
    exact (Short.raiseL n).contDiff.contDiffAt.comp (f:=fun q => q.2.2)
      q (contDiffAt_snd.comp q contDiffAt_snd)
  have hc : ContDiffAt ℝ ∞ (fun q : Jet (Ambient n) => q.2.1) q := by fun_prop
  exact (hc.smul ha).add ((contDiffAt_fst.norm ℝ hy).smul hb)

theorem direction_smooth (hy : q.1 ≠ 0) (hp : position q ≠ 0) :
    ContDiffAt ℝ ∞ direction q :=
  (contDiffAt_fst.norm ℝ hy).smul ((angle_smooth hp).comp q (position_smooth hy))

theorem height_smooth (hy : q.1 ≠ 0) (hp : position q ≠ 0)
    (hχ : ContDiffAt ℝ ∞ χ (‖position q‖⁻¹)) :
    ContDiffAt ℝ ∞ (height χ) q :=
  hχ.comp (f:=fun q => ‖position q‖⁻¹) q
    (((position_smooth hy).norm ℝ hp).inv (norm_ne_zero_iff.mpr hp))

theorem recover {q : P → Jet (Ambient n)} {r : P → ℝ} {J : P → Short.Endomorphism n}
    (hq : ContinuousOn q S) (hy : ∀ p ∈ S, (q p).1 ≠ 0)
    (hp : ∀ p ∈ S, position (q p) ≠ 0) (hχ : ∀ p ∈ S, ContDiffAt ℝ ∞ χ (‖position (q p)‖⁻¹))
    (hr : ContinuousOn r S) (hr' : ∀ p ∈ S, r p ≠ 0) (hJ : ContinuousOn J S)
    (j : ℕ) :
    ∃ R : P × Derivatives n → (Ambient n) [×j]→L[ℝ] ℝ, ContinuousOn R (S ×ˢ univ) ∧
      ∀ p ∈ S, ∀ u s : Ambient n → ℝ, ∀ y : Ambient n, q p = input s y →
        ContDiffAt ℝ ∞ s y → ContDiffAt ℝ ∞ u (r p • direction (q p)) →
        (u ∘ (r p • (direction ∘ input s))) =ᶠ[𝓝 y] height χ ∘ input s →
        (∀ v, fderiv ℝ (direction ∘ input s) y (J p v) = v) →
        iteratedFDeriv ℝ j u (r p • direction (q p)) = R (p,derivatives s y) := by
  have hf : MapsTo Prod.fst (S ×ˢ (univ : Set (Derivatives n))) S := fun _ h => h.1
  obtain ⟨R,hR,he⟩ := recover_input (X:=direction) (T:=height χ)
    (hq.comp continuous_fst.continuousOn hf) (D:=Prod.snd) continuous_snd.continuousOn
    (fun p h => direction_smooth (hy p.1 h.1) (hp p.1 h.1))
    (fun p h => height_smooth (hy p.1 h.1) (hp p.1 h.1) (hχ p.1 h.1))
    (hr.comp continuous_fst.continuousOn hf) (fun p h => hr' p.1 h.1)
    (hJ.comp continuous_fst.continuousOn hf) j
  refine ⟨R,hR,?_⟩
  intro p h u s y hq' hs hu hc hi
  exact he (p,derivatives s y) ⟨h,mem_univ _⟩ u s y hq' rfl hs hu hc hi

end Recovery

end ParabolicCurvature.Analysis.Polar
