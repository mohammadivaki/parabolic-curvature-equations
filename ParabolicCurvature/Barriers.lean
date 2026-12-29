import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spherical barriers for the Euclidean and spherical problems -/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

open Real

variable {ι : Type*} {n : ℕ} {a b d L H q : ℝ}

/-- The curvature of a round sphere is n/r in our normalization. -/
theorem euclidean_barriers (hn : 0 < n) (hd : d < -1) (hl : 0 < L) (_hh : 0 < H) :
    ∃ r : ℝ, 1 < r ∧
      (∀ y ≥ L, n / r⁻¹ < (r⁻¹)^d * y) ∧ (∀ y ≤ H, r^d * y < n / r) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht := tendsto_rpow_atTop (show 0 < -(d+1) by linarith)
  obtain ⟨r,h₁,h₂,h₃⟩ := ((eventually_gt_atTop (1:ℝ)).and
    ((ht.eventually (eventually_gt_atTop ((n:ℝ)/L))).and
      (ht.eventually (eventually_gt_atTop (H/(n:ℝ)))))).exists
  have hr : 0 < r := by linarith
  have ha := inv_pos.mpr hr
  refine ⟨r,h₁,?_,?_⟩
  · intro y hy
    rw [div_lt_iff₀ ha,mul_right_comm,← rpow_add_one ha.ne',inv_rpow hr.le]
    rw [rpow_neg hr.le] at h₂
    exact ((div_lt_iff₀ hl).mp h₂).trans_le (mul_le_mul_of_nonneg_left hy
      (inv_pos.mpr (rpow_pos_of_pos hr _)).le)
  · intro y hy
    rw [lt_div_iff₀ hr,mul_right_comm,← rpow_add_one hr.ne']
    rw [rpow_neg hr.le,div_lt_iff₀ hn',inv_mul_eq_div,lt_div_iff₀ (rpow_pos_of_pos hr _)] at h₃
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hy (rpow_pos_of_pos hr _).le).trans_lt h₃

theorem positive_range [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι]
    {φ : ι → ℝ} (hc : Continuous φ) (hp : ∀ i, 0 < φ i) :
    ∃ L H : ℝ, 0 < L ∧ 0 < H ∧ ∀ i, L ≤ φ i ∧ φ i ≤ H := by
  obtain ⟨i,_,h₁⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  obtain ⟨j,_,h₂⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  exact ⟨_,_,hp i,hp j,fun _ => ⟨h₁ trivial,h₂ trivial⟩⟩

theorem homogeneous_barriers [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι]
    {φ : ι → ℝ} (hn : 0 < n) (hd : d < -1) (hc : Continuous φ) (hp : ∀ i, 0 < φ i) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ (∀ i, n/a < a^d * φ i) ∧ (∀ i, b^d * φ i < n/b) := by
  obtain ⟨L,H,hl,hh,hφ⟩ := positive_range hc hp
  obtain ⟨r,hr,h₁,h₂⟩ := euclidean_barriers hn hd hl hh
  have hr' : 0 < r := by linarith
  exact ⟨r⁻¹,r,inv_pos.mpr hr', (inv_lt_one_of_one_lt₀ hr).trans hr,
    fun i => h₁ _ (hφ i).1,fun i => h₂ _ (hφ i).2⟩


private theorem spherical_scale {r : ℝ} (hr : 0 < sin r) (y c q : ℝ) :
    (c * sin r ^ (1-q) * y) * sin r ^ (q-1) = c * y := by
  rw [mul_right_comm, mul_assoc c, ← rpow_add hr, show 1-q + (q-1) = 0 by ring, rpow_zero, mul_one]

private theorem spherical_curvature {r : ℝ} (hr : 0 < sin r) (n : ℕ) (q : ℝ) :
    (n * cos r / sin r) * sin r ^ (q-1) = n * cos r * sin r ^ (q-2) := by
  rw [show q-1 = q-2+1 by ring, rpow_add_one hr.ne']
  field_simp

/-- Choice of both barriers and the constant in Corollary 3.6. -/
theorem sphere_barriers [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι]
    {φ : ι → ℝ} (hn : 0 < n) (hq : 2 < q) (hb : 0 < b) (hb' : b < π / 2)
    (hc : Continuous φ) (hp : ∀ i, 0 < φ i) :
    ∃ c a : ℝ, 0 < c ∧ 0 < a ∧ a < b ∧
      (∀ i, n * cos a / sin a < c * sin a ^ (1-q) * φ i) ∧
      (∀ i, c * sin b ^ (1-q) * φ i < n * cos b / sin b) := by
  obtain ⟨L,H,hl,hh,hφ⟩ := positive_range hc hp
  have hb₁ := sin_pos_of_pos_of_lt_pi hb (by linarith)
  have hb₂ := cos_pos_of_mem_Ioo (show b ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith,hb'⟩)
  have hq' : 0 < q - 2 := by linarith
  obtain ⟨c,hc₁,hc₂⟩ := exists_between
    (show 0 < n * cos b * sin b ^ (q-2) / H by positivity)
  have hcont : Continuous (fun t : ℝ => n * cos t * sin t ^ (q-2)) :=
    (continuous_const.mul continuous_cos).mul
      (continuous_sin.rpow_const (fun _ => Or.inr hq'.le))
  have near : ∀ᶠ t : ℝ in 𝓝[>] 0, n * cos t * sin t ^ (q-2) < c * L :=
    hcont.continuousWithinAt.eventually (gt_mem_nhds (by
      simp only [sin_zero, zero_rpow hq'.ne', mul_zero]
      exact mul_pos hc₁ hl))
  obtain ⟨a,ha,hab,hac⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hb)).and near)).exists
  have ha₁ := sin_pos_of_pos_of_lt_pi ha (by linarith)
  refine ⟨c,a,hc₁,ha,hab,?_,?_⟩
  · intro i
    apply lt_of_mul_lt_mul_right _ (rpow_pos_of_pos ha₁ (q-1)).le
    rw [spherical_curvature ha₁, spherical_scale ha₁]
    exact hac.trans_le (mul_le_mul_of_nonneg_left (hφ i).1 hc₁.le)
  · intro i
    apply lt_of_mul_lt_mul_right _ (rpow_pos_of_pos hb₁ (q-1)).le
    rw [spherical_curvature hb₁, spherical_scale hb₁]
    exact (mul_le_mul_of_nonneg_left (hφ i).2 hc₁.le).trans_lt ((lt_div_iff₀ hh).mp hc₂)

end ParabolicCurvature
