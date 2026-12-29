import Mathlib.Basic.Real.Sign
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

/-- Young's inequality for the mixed derivative term in Lemma 5.3. -/
theorem young_mixed {ζ : ℝ} (hz : 0 < ζ) (a D : ℝ) :
    2 * (q-1) * a * D ≤ |q-1| * (ζ * a^2 + D^2 / ζ) := by
  have H : 2 * |a| * |D| ≤ ζ * a^2 + D^2 / ζ := by
    apply le_of_mul_le_mul_left _ hz
    rw [mul_add,mul_div_cancel₀ _ hz.ne']
    nlinarith only [sq_nonneg (ζ * |a| - |D|),sq_abs D,
      congrArg (fun x : ℝ => ζ^2 * x) (sq_abs a)]
  refine (le_abs_self _).trans ?_
  simp only [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  exact (show 2 * |q-1| * |a| * |D| = |q-1| * (2 * |a| * |D|) by ring).trans_le
    (mul_le_mul_of_nonneg_left H (abs_nonneg _))

/-- The parameter ζ = sgn(q−1) q φ/s cancels the support term for
both ranges q > 1 and q < 0. -/
theorem young_power {m : ℝ} (hs : 0 < s) (hm : 0 < m) (hq : 0 < q * (q-1)) (a D : ℝ) :
    2*(q-1)*a*D ≤ q*(q-1)*m/s*a^2 + (q-1)*s/(q*m)*D^2 := by
  let ζ := Real.sign (q-1) * q * m / s
  have hz : 0 < ζ := by
    rcases mul_pos_iff.mp hq with ⟨hp,hp'⟩|⟨hn,hn'⟩
    · unfold ζ
      rw [Real.sign_of_pos hp']
      positivity
    · unfold ζ
      rw [Real.sign_of_neg hn',neg_one_mul]
      exact div_pos (mul_pos (neg_pos.mpr hn) hm) hs
  refine (young_mixed (q:=q) hz a D).trans_eq ?_
  have hne := left_ne_zero_of_mul hq.ne'
  unfold ζ
  rcases mul_pos_iff.mp hq with ⟨_,hp⟩|⟨_,hn⟩
  · rw [Real.sign_of_pos hp,abs_of_pos hp]
    field_simp
  · rw [Real.sign_of_neg hn,abs_of_neg hn]
    field_simp
    ring

theorem lemma_5_3 (hs : 0 < s) (hφ : 0 < φ 0) (hc : ContDiffAt ℝ 2 φ 0)
    (hq : 0 < q * (q - 1)) (a : ℝ) :
    -(deriv (deriv (fun t : ℝ => (s + t*a) ^ (1-q) * φ t)) 0) ≤
      -q * s^(1-q) * φ 0 ^ (1-1/q) * deriv (deriv (fun t => φ t ^ (1/q))) 0 := by
  rw [neg_mul,neg_mul,neg_mul,neg_le_neg_iff,
    (power_DD hs hc q a).deriv,(rpow_DD hc hφ (1/q)).deriv]
  have hw : φ 0 ^ (1-1/q) * φ 0 ^ (1/q) = φ 0 := by
    rw [← Real.rpow_add hφ,sub_add_cancel,Real.rpow_one]
  rw [← mul_assoc, mul_assoc (q*s^(1-q)), hw,mul_comm q, mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos hs _).le
  have hy := young_power hs hφ hq a (deriv φ 0)
  have hn := left_ne_zero_of_mul hq.ne'
  rw [← sub_nonneg]
  refine (mul_nonneg (inv_pos.mpr hs).le (sub_nonneg.mpr hy)).trans_eq ?_
  field_simp
  ring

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
