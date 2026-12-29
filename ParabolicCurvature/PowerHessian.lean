import ParabolicCurvature.PowerJet

/-! # Lemma 5.3. The Hessian of s^(1-q) φ in the support and normal variables

Along a normal geodesic the second derivative of φ represents its
covariant Hessian. Varying s linearly at the same time includes the two
mixed derivatives in the formula. -/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

variable {s q : ℝ} {φ : ℝ → ℝ}

private theorem complete {q m : ℝ} (hq : q ≠ 0) (hm : 0 < m) (a D H : ℝ) :
    H + 2 * (1-q) * a * D + q*(q-1)*a^2 * m -
      q*m*((1/q)*H/m + (1/q)*(1/q-1)*(D/m)^2) =
      m * (q*(q-1)) * (a - D/(q*m))^2 := by
  field_simp
  ring

/-- The nonnegative remainder in the estimate of Lemma 5.3. -/
theorem power_hessian_identity (hs : 0 < s) (hφ : 0 < φ 0)
    (hc : ContDiffAt ℝ 2 φ 0) (hq : q ≠ 0) (a : ℝ) :
    deriv (deriv (fun t : ℝ => (s + t*a) ^ (1-q) * φ t)) 0 -
      q * s^(1-q) * φ 0 ^ (1-1/q) * deriv (deriv (fun t => φ t ^ (1/q))) 0 =
      s^(1-q) * φ 0 * (q*(q-1)) * (a/s - deriv φ 0/(q*φ 0))^2 := by
  rw [(power_DD hs hc q a).deriv,(rpow_DD hc hφ (1/q)).deriv]
  have hw : φ 0 ^ (1-1/q) * φ 0 ^ (1/q) = φ 0 := by
    rw [← Real.rpow_add hφ,sub_add_cancel,Real.rpow_one]
  rw [← mul_assoc, mul_assoc (q*s^(1-q)), hw]
  linear_combination s^(1-q) * complete hq hφ (a/s) (deriv φ 0) (deriv (deriv φ) 0)

theorem lemma_5_3 (hs : 0 < s) (hφ : 0 < φ 0) (hc : ContDiffAt ℝ 2 φ 0)
    (hq : 0 < q * (q - 1)) (a : ℝ) :
    -(deriv (deriv (fun t : ℝ => (s + t*a) ^ (1-q) * φ t)) 0) ≤
      -q * s^(1-q) * φ 0 ^ (1-1/q) * deriv (deriv (fun t => φ t ^ (1/q))) 0 := by
  have hh := power_hessian_identity hs hφ hc (left_ne_zero_of_mul hq.ne') a
  have hp := Real.rpow_pos_of_pos hs (1-q)
  rw [neg_mul,neg_mul,neg_mul,neg_le_neg_iff,← sub_nonneg,hh]
  exact mul_nonneg (mul_nonneg (mul_nonneg hp.le hφ.le) hq.le) (sq_nonneg _)

theorem lemma_5_3_expanded (hs : 0 < s) (hφ : 0 < φ 0) (hc : ContDiffAt ℝ 2 φ 0)
    (hq : 0 < q * (q - 1)) (a : ℝ) :
    -(q*(q-1)*s^(-q-1)*φ 0*a^2) - 2*(1-q)*s^(-q)*deriv φ 0*a -
      s^(1-q)*deriv (deriv φ) 0 ≤
      -q * s^(1-q) * φ 0 ^ (1-1/q) * deriv (deriv (fun t => φ t ^ (1/q))) 0 := by
  have hh := lemma_5_3 hs hφ hc hq a
  rw [(power_DD hs hc q a).deriv] at hh
  refine le_trans (le_of_eq ?_) hh
  rw [Real.rpow_sub_one hs.ne',show 1-q = 1+(-q) by ring,Real.rpow_add hs,Real.rpow_one]
  field_simp
  ring

end ParabolicCurvature
