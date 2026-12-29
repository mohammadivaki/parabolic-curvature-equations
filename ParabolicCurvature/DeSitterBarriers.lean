import ParabolicCurvature.Hyperbolic

/-! # The two barriers in the proof of Theorem 3.16 -/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

open Real

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] {q a : ℝ} {φ : ι → ℝ → ℝ}

/-- The normals of the slices in de Sitter space are unit speed radial
geodesics in hyperbolic space. Here φ i t is the datum at distance t
in direction i. -/
theorem hyperbolic_lower (hq : q < 0) (hp : ∀ i t, 0 < φ i t)
    (h : ∀ i, ContDiff ℝ 2 (fun t => φ i t ^ (1/q)))
    (h₁ : Continuous (fun i => φ i 0 ^ (1/q)))
    (h₂ : Continuous (fun i => deriv (fun t => φ i t ^ (1/q)) 0))
    (hψ : ∀ i, ∀ t : ℝ, 0 ≤ t → deriv (deriv (fun r => φ i r ^ (1/q))) t ≤ φ i t ^ (1/q)) :
    ∃ d : ℝ, 0 < d ∧ ∀ i, ∀ t : ℝ, 0 ≤ t → d * cosh t ≤ cosh t ^ (1-q) * φ i t := by
  obtain ⟨B,hB,hg⟩ := Hyperbolic.uniform_growth (ψ:=fun i t => φ i t ^ (1/q)) h h₁ h₂ hψ
  refine ⟨B^q, Real.rpow_pos_of_pos hB _,fun i t ht => ?_⟩
  have hc := cosh_pos t
  have hh := rpow_le_rpow_of_nonpos (rpow_pos_of_pos (hp i t) _) (hg i t ht) hq.le
  rw [mul_rpow hB.le hc.le,one_div,rpow_inv_rpow (hp i t).le hq.ne] at hh
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh (rpow_pos_of_pos hc (1-q)).le)
  rw [mul_left_comm,← rpow_add hc,sub_add_cancel,rpow_one]

/-- The factor φ need not have a positive infimum on the whole hyperboloid. -/
theorem deSitter_barriers (n : ℕ) (hn : 0 < n) (ha : 0 < a) (hq : q < 0)
    (hp : ∀ i t, 0 < φ i t) (hM : ∃ M : ℝ, ∀ i t, φ i t ≤ M)
    (h : ∀ i, ContDiff ℝ 2 (fun t => φ i t ^ (1/q)))
    (h₁ : Continuous (fun i => φ i 0 ^ (1/q)))
    (h₂ : Continuous (fun i => deriv (fun t => φ i t ^ (1/q)) 0))
    (hψ : ∀ i, ∀ t : ℝ, 0 ≤ t → deriv (deriv (fun r => φ i r ^ (1/q))) t ≤ φ i t ^ (1/q)) :
    ∃ b c : ℝ, a < b ∧ 0 < c ∧
      (∀ i, c * cosh a ^ (1-q) * φ i a < n * tanh a) ∧
      (∀ i, ∀ t ≥ b, n * tanh t < c * cosh t ^ (1-q) * φ i t) := by
  obtain ⟨M,hM⟩ := hM
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hta : 0 < tanh a := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.mpr ha) (cosh_pos a)
  have hc := rpow_pos_of_pos (cosh_pos a) (1-q)
  let c := n * tanh a / (cosh a ^ (1-q) * (|M|+1))
  have hc' : 0 < c := by unfold c; positivity
  obtain ⟨d,hd,hg⟩ := hyperbolic_lower hq hp h h₁ h₂ hψ
  refine ⟨max (a+1) (n/(c*d)),c,lt_of_lt_of_le (by linarith) (le_max_left ..),hc',?_,?_⟩
  · intro i
    have hh := (hM i a).trans (le_abs_self M)
    rw [mul_assoc]
    refine (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left
      (show φ i a < |M|+1 by linarith) hc) hc').trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity)
  · intro i t ht
    have ht' : 0 < t := by linarith [(le_max_left ..).trans ht]
    have hn₁ : tanh t < 1 := by
      rw [tanh_eq_sinh_div_cosh,div_lt_one (cosh_pos t)]
      exact sinh_lt_cosh _
    have ht₁ := (div_le_iff₀ (mul_pos hc' hd)).mp ((le_max_right ..).trans ht)
    have ht₂ : t ≤ cosh t := (self_le_sinh_iff.mpr ht'.le).trans (sinh_lt_cosh _).le
    rw [mul_assoc]
    refine (mul_lt_of_lt_one_right hn' hn₁).trans_le ?_
    refine ht₁.trans ?_
    rw [mul_comm t, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left ht₂ hd.le).trans (hg i t ht'.le)) hc'.le

end ParabolicCurvature
