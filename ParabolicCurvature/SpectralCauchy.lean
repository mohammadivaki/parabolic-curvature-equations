import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Cauchy bounds for real derivatives of complex polynomials -/

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace ParabolicCurvature.Invariants

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000


variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {x : E} {r b : ℝ}

theorem regular_real_deriv (hf : ContDiff ℂ ∞ f) : ContDiff ℂ ∞ (fderiv ℝ f) := by
  let L := ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℂ
  have he : fderiv ℝ f = L ∘ fderiv ℂ f :=
    funext fun _ ↦ (hf.differentiable (by simp) _).fderiv_restrictScalars ℝ
  rw [he]
  exact L.contDiff.comp (hf.fderiv_right (by simp))

theorem cauchy_deriv (hf : ContDiff ℂ ∞ f) (hr : 0 < r)
    (hb : ∀ y ∈ ball x r, ‖f y‖ ≤ b) :
    ‖fderiv ℝ f x‖ ≤ 2*b/r := by
  rw [(hf.differentiable (by simp) x).fderiv_restrictScalars ℝ,
    ContinuousLinearMap.norm_restrictScalars]
  refine Complex.norm_fderiv_le_div_of_mapsTo_ball
    (hf.differentiable (by simp)).differentiableOn ?_ hr
  intro y hy
  rw [mem_closedBall,dist_eq_norm,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hb _ hy) (hb _ (mem_ball_self hr)))

def factor : ℕ → ℝ
  | 0 => 1
  | k+1 => factor k * 2^k * 4

theorem cauchy (k : ℕ) (hf : ContDiff ℂ ∞ f) (hr : 0 < r)
    (hb : ∀ y ∈ ball x r, ‖f y‖ ≤ b) :
    ‖iteratedFDeriv ℝ k f x‖ ≤ factor k * (r⁻¹)^k * b := by
  induction k generalizing F r b with
  | zero => simpa [factor] using hb _ (mem_ball_self hr)
  | succ k ih =>
    rw [← norm_iteratedFDeriv_fderiv]
    have he : factor (k+1) * (r⁻¹)^(k+1) * b =
        factor k * ((r/2)⁻¹)^k * (2*b/(r/2)) := by
      rw [factor,inv_div,div_pow,pow_succ]
      simp only [div_eq_mul_inv,inv_pow]
      ring
    rw [he]
    apply ih (regular_real_deriv hf) (half_pos hr)
    intro y hy
    refine cauchy_deriv hf (half_pos hr) (fun u hu ↦ hb u ?_)
    exact mem_ball.mpr ((dist_triangle u y x).trans_lt
      ((add_lt_add (mem_ball.mp hu) (mem_ball.mp hy)).trans_eq (add_halves r)))

end ParabolicCurvature.Invariants
