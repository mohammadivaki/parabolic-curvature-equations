import ParabolicCurvature.EvolutionPower
import ParabolicCurvature.TensorMaximum

/-! # The largest curvature estimates in Sections 5.2 and 5.3 -/
noncomputable section
open Filter Topology
open scoped ContDiff

namespace ParabolicCurvature.Evolution

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {c : Chart n U V} {r : c.Radial} {b : MatrixField U n} {d : Datum r} {f : Curvature c}

open Curvature
variable {q C a ε : ℝ} {φ : V → ℝ} {i : Fin n}

/-- Diagonal part of (5.6) and its space form counterpart. -/
theorem power_shape (h : c.Motion (velocity d f)) (hp : Power d q φ)
    (hΦ : f.Φ = id) (i : Fin n) :
    driftL d f (c.A i i) =
      (c.σ * f.square - c.K * f.tr - d.linearPart i) * c.κ i +
      c.K * (2 * f.value c.z - d.value c.z) + secondF f i -
      (c.σ * q * d.value c.z + d.yy i) * c.κ i^2 := by
  obtain ⟨he,h₁,h₂⟩ := outer_identity hΦ
  have hh := lemma_4_2 d f h i i
  rw [f.tensorL_eq h.toFrame] at hh
  have hv := d.expand i
  rw [hp.xx_zero,Datum.constantPart,mul_assoc c.σ d.ds,hp.support_partial] at hv
  rw [driftL,hh,reaction,Curvature.quadratic,secondF,show Chart.δ i i = 1 by simp [Chart.δ],
    h₁,h₂,velocity,he]
  linear_combination -hv

theorem top_inequality (h : c.Motion (velocity d f)) (hp : Power d q φ)
    (hq : 0 < q * (q-1)) (hΦ : f.Φ = id)
    (hw : ∀ i, 0 ≤ f.w i) (hconc : secondF f i ≤ 0)
    (hm : PastMax c (fun y => c.h i i y / c.g i i y)) :
    q * (c.σ + Power.ratio c q φ i) * d.value c.z * c.κ i ^ 2 ≤
      (c.σ * f.square - c.K * f.tr - d.linearPart i) * c.κ i +
      c.K * (2 * f.value c.z - d.value c.z) := by
  have h₀ : 0 ≤ f.prime := by rw [(outer_identity hΦ).2.1]; norm_num
  obtain ⟨h₁,h₂⟩ := f.tensor_maximum h.toFrame i h₀ hw hm
  have hh := power_shape h hp hΦ i
  simp only [driftL,h₂,zero_mul,Finset.sum_const_zero,add_zero] at hh
  linarith only [h₁,hh,hconc,mul_le_mul_of_nonneg_right (hp.estimate hq i) (sq_nonneg (c.κ i))]

theorem square_le_max (h : c.Frame) (hk : ∀ j, 0 < c.κ j) (hw : ∀ j, 0 ≤ f.w j)
    (hm : ∀ j, c.κ j ≤ c.κ i) :
    f.square ≤ f.value c.z * c.κ i := by
  rw [Curvature.square,← f.trace_eq h,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hm j) (mul_nonneg (hw j) (hk j).le)

/-- Theorem 3.13(i). C bounds each summand in the definition of Λε,
after inserting the bounds for F. -/
theorem top_flat_lambda (h : c.Motion (velocity d f)) (hp : Power d q φ)
    (hq : 2 < q) (hΦ : f.Φ = id) (hK : c.K = 0) (hσ : c.σ = 1)
    (hw : ∀ j, 0 ≤ f.w j) (hconc : secondF f i ≤ 0)
    (hk : 0 < c.κ i) (hs : ∀ j, f.w j * c.κ j ^ 2 ≤ C)
    (hl : -C ≤ d.linearPart i) (ha : 0 < a) (hd : a ≤ d.value c.z)
    (he : 0 < ε) (hr : ε ≤ 1 + Power.ratio c q φ i)
    (hm : PastMax c (fun y => c.h i i y / c.g i i y)) :
    c.κ i ≤ ((n:ℝ)*C+C) / (q*ε*a) := by
  have hq' : 0 < q := by linarith
  have ht := top_inequality h hp (mul_pos hq' (by linarith)) hΦ hw hconc hm
  rw [hK,hσ] at ht
  have h₁ : f.square ≤ (n:ℝ)*C := by
    simpa [Curvature.square] using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hs j)
  have h₂ : q * ε * a ≤ q * (1 + Power.ratio c q φ i) * d.value c.z :=
    mul_le_mul (mul_le_mul_of_nonneg_left hr hq'.le) hd ha.le
      (mul_nonneg hq'.le (he.le.trans hr))
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_iff_left₀ hk).mp (by
    linarith only [ht,mul_le_mul_of_nonneg_right h₂ (sq_nonneg (c.κ i)),
      mul_le_mul_of_nonneg_right h₁ hk.le,mul_le_mul_of_nonneg_right hl hk.le])

/-- Theorem 3.13(ii) with the improvement from F ≤ f at a maximum of κ. -/
theorem top_flat (h : c.Motion (velocity d f)) (hp : Power d q φ)
    (hq : 2 < q) (hΦ : f.Φ = id) (hK : c.K = 0) (hσ : c.σ = 1)
    (hw : ∀ j, 0 ≤ f.w j) (hconc : secondF f i ≤ 0)
    (hk : ∀ j, 0 < c.κ j) (hmax : ∀ j, c.κ j ≤ c.κ i)
    (hF : f.value c.z ≤ d.value c.z)
    (hl : -C ≤ d.linearPart i) (ha : 0 < a) (hd : a ≤ d.value c.z)
    (he : 0 < ε) (hr : ε ≤ (q-1)/q + Power.ratio c q φ i)
    (hm : PastMax c (fun y => c.h i i y / c.g i i y)) :
    c.κ i ≤ C / (q*ε*a) := by
  have hq' : 0 < q := by linarith
  have ht := top_inequality h hp (mul_pos hq' (by linarith)) hΦ hw hconc hm
  rw [hK,hσ] at ht
  have h₁ := (square_le_max h.toFrame hk hw hmax).trans (mul_le_mul_of_nonneg_right hF (hk i).le)
  have h₂ : q * ε * a + d.value c.z ≤ q * (1 + Power.ratio c q φ i) * d.value c.z := by
    have hh := mul_le_mul_of_nonneg_left hr hq'.le
    rw [mul_add,mul_div_cancel₀ _ hq'.ne'] at hh
    linarith only [mul_le_mul_of_nonneg_right hh hp.value_pos.le,
      mul_le_mul_of_nonneg_left hd (mul_pos hq' he).le]
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_iff_left₀ (hk i)).mp (by
    linarith only [ht,mul_le_mul_of_nonneg_right h₂ (sq_nonneg (c.κ i)),
      mul_le_mul_of_nonneg_right h₁ (hk i).le,mul_le_mul_of_nonneg_right hl (hk i).le])

/-- The upper curvature estimate under (3.10). -/
theorem top_deSitter (h : c.Motion (velocity d f)) (hp : Power d q φ)
    (hq : q < 0) (hΦ : f.Φ = id) (hK : c.K = 1) (hσ : c.σ = -1)
    (hw : ∀ j, 0 ≤ f.w j) (hconc : secondF f i ≤ 0)
    (hk : 0 < c.κ i) (hF : f.value c.z ≤ n * c.κ i)
    (hl : -C ≤ d.linearPart i) (ha : 0 < a) (hd : a ≤ d.value c.z)
    (he : 0 < ε) (hr : Power.ratio c q φ i ≤ 1 - ε)
    (hm : PastMax c (fun y => c.h i i y / c.g i i y)) :
    c.κ i ≤ (C+2*n) / (-q*ε*a) := by
  have ht := top_inequality h hp (mul_pos_of_neg_of_neg hq (by linarith)) hΦ hw hconc hm
  rw [hK,hσ] at ht
  have h₂ : -q * ε * a ≤ q * (-1 + Power.ratio c q φ i) * d.value c.z := by
    have hq' := neg_pos.mpr hq
    have hh := mul_le_mul_of_nonpos_left hr hq.le
    linarith only [mul_le_mul_of_nonneg_right hh hp.value_pos.le,
      mul_le_mul_of_nonneg_left hd (mul_pos hq' he).le]
  rw [le_div_iff₀ (mul_pos (mul_pos (neg_pos.mpr hq) he) ha)]
  exact (mul_le_mul_iff_left₀ hk).mp (by
    linarith only [ht,mul_le_mul_of_nonneg_right h₂ (sq_nonneg (c.κ i)),hp.value_pos,hF,
      mul_nonneg (square_nonneg hw) hk.le,mul_nonneg (tr_nonneg hw) hk.le,
      mul_le_mul_of_nonneg_right hl hk.le])

end ParabolicCurvature.Evolution
