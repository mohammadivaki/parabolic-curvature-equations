import ParabolicCurvature.LatitudeFirey
import ParabolicCurvature.PowerJet

/-! # The meridional condition in Remark 3.10 -/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

namespace Latitude
open Real MeasureTheory

variable {n k : ℕ} {h d e s ψ : ℝ → ℝ} {x : ℝ}


variable {v w : ℝ → ℝ} {C p : ℝ}

/-- The restriction of the spherical Hessian inequality to each meridian. -/
def Meridional (a : ℝ) (ψ : ℝ → ℝ) : Prop :=
  ∀ x ∈ I, 0 ≤ deriv (deriv (fun t => ψ t ^ (-1/a))) x + ψ x ^ (-1/a)

theorem meridional_test {a : ℝ} (ha : 0 < a) (hc : ContDiffAt ℝ 2 ψ x)
    (hp : 0 < ψ x) (h : Meridional a ψ) (hx : x ∈ I) :
    test a (ψ x) (deriv ψ x) (deriv (deriv ψ) x) ≤ 0 := by
  have hh := h x hx
  rw [(rpow_DD hc hp (-1/a)).deriv] at hh
  have hj := mul_nonneg (div_pos (mul_pos ha hp) (rpow_pos_of_pos hp (-1/a))).le hh
  apply neg_nonneg.mp
  convert hj using 1
  unfold test
  field_simp
  ring

theorem remark_3_10 (h₁ : 1 ≤ p)
    (R : Rotational n k C s v w (fun t => ψ t * s t ^ (p-1)))
    (hs : ∀ t ∈ band, 0 < s t) (hp : ∀ t ∈ band, 0 < ψ t)
    (hc : ∀ t ∈ I, ContDiffAt ℝ 2 ψ t)
    (ht : Meridional (p+k-1) ψ) :
    ∀ x ∈ I, 0 < G n k (fun t => ψ t * s t ^ (p-1)) x ∧ 0 < w x + s x ∧
      (1 < k → 0 < parallel s v x) := by
  have hψ (t) (h : t ∈ I) := ((hc t h).differentiableAt (by simp)).hasDerivAt
  have hψ' (t) (h : t ∈ I) :=
    (((hc t h).derivWithin (m:=1) le_rfl).differentiableAt (by simp)).hasDerivAt
  have hpos (t) (h : t ∈ I) :=
    mul_pos (hp t (Ioo_subset_Icc_self h)) (rpow_pos_of_pos (hs t (Ioo_subset_Icc_self h)) (p-1))
  have hk : (0:ℝ) < k := by exact_mod_cast R.degree
  have hL : ContinuousOn (fun t => C * parallel s v t ^ (k-1)) I := by
    have hT : ContinuousOn tan I :=
      fun t h => (tan_derivative h).continuousAt.continuousWithinAt
    exact continuousOn_const.mul (((R.smooth.mono Ioo_subset_Icc_self).sub
      ((R.slope.mono Ioo_subset_Icc_self).mul hT)).pow _)
  have he : p + k - 1 = p - 1 + k := by ring
  rw [he] at ht
  have hu := power_firey (R.degree.trans R.order) R.degree (sub_nonneg.mpr h₁)
    R.continuous hp hs hψ hψ' R.first R.second hL (fun _ hx => R.weight hpos hx)
    R.convex (fun _ hx => R.identity hx)
    (fun t h => meridional_test (by linarith) (hc t h) (hp t (Ioo_subset_Icc_self h)) ht h)
  intro x hx
  have hj := hu x hx
  refine ⟨hj,?_,?_⟩
  · rw [R.identity hx] at hj
    exact pos_of_mul_pos_right hj (R.weight hpos hx).le
  intro hk'
  apply (R.transverse x hx).lt_of_ne
  intro heq
  have hh := R.weight hpos hx
  rw [← heq,zero_pow (Nat.sub_pos_of_lt hk').ne',mul_zero] at hh
  exact lt_irrefl _ hh

end Latitude
end ParabolicCurvature
