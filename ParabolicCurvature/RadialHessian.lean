import ParabolicCurvature.PowerJet
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The spatial Hessian test for Corollary 3.5 -/
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

open scoped RealInnerProductSpace
open Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x v : E} {r : ℝ}

/-- Second directional derivative in a straight line. The variables s
and ν of the prescribed function remain fixed in this derivative. -/
def lineHessian (f : E → ℝ) (x v : E) :=
  deriv (deriv (fun t : ℝ => f (x + t • v))) 0

theorem norm_power_hessian (r : ℝ) (hx : x ≠ 0) (v : E) :
    lineHessian (fun y => ‖y‖^r) x v =
      (‖x‖^2)^(r/2) * (r / (‖x‖^2)^2) *
        (‖x‖^2 * ‖v‖^2 + (r-2) * ⟪x,v⟫^2) := by
  let g (t : ℝ) := ‖x‖^2 + 2 * t * ⟪x,v⟫ + t^2 * ‖v‖^2
  have he : (fun t : ℝ => ‖x + t • v‖^r) = fun t => g t ^ (r/2) := by
    funext t
    have hid : g t = ‖x + t • v‖^2 := by
      rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
      unfold g
      ring
    rw [hid,← Real.rpow_natCast_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  have hg : ContDiff ℝ 2 g := by unfold g; fun_prop
  have h₀ : g 0 = ‖x‖^2 := by simp [g]
  have h₁ : deriv g = fun t => 2 * ⟪x,v⟫ + 2 * t * ‖v‖^2 := by
    funext t
    have d := hasDerivAt_id' t
    have d' := (((d.const_mul 2).mul_const ⟪x,v⟫).const_add (‖x‖^2)).add
      ((d.pow 2).mul_const (‖v‖^2))
    unfold g
    simpa using! d'.deriv
  have h₂ : deriv (deriv g) 0 = 2 * ‖v‖^2 := by
    rw [h₁]
    simp
  have hp := norm_pos_iff.mpr hx
  have h := (rpow_DD hg.contDiffAt (show 0 < g 0 by rw [h₀]; positivity) (r/2)).deriv
  rw [h₂,h₁,h₀] at h
  unfold lineHessian
  rw [he,h]
  field_simp
  ring

theorem norm_power_positive (hr : 1 < r) (hx : x ≠ 0) (hv : v ≠ 0) :
    0 < lineHessian (fun y => ‖y‖^r) x v := by
  have hp := norm_pos_iff.mpr hx
  have hq := norm_pos_iff.mpr hv
  have hr' : 0 < r := by linarith
  rw [norm_power_hessian r hx]
  refine mul_pos (by positivity) ?_
  have hi : ⟪x,v⟫^2 ≤ ‖x‖^2 * ‖v‖^2 := by
    rw [← mul_pow,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x v) 2
  rcases (sq_nonneg ⟪x,v⟫).eq_or_lt with h|h
  · rw [← h,mul_zero,add_zero]
    positivity
  · nlinarith [mul_pos (sub_pos.mpr hr) h]

end ParabolicCurvature
