import ParabolicCurvature.SpectralSchwarz
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! # The fibers of the elementary invariants -/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

variable {n : ℕ} {x y : Fin n → ℝ} {F : (Fin n → ℝ) → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000


namespace Elementary

open Finset

theorem product (x : Fin n → ℝ) (t : ℝ) :
    (∏ i, (x i - t)) =
      ∑ p ∈ Finset.range (n+1), sigma p x * (-t)^(n-p) := by
  simp only [sub_eq_add_neg]
  rw [Finset.prod_add x (fun _ ↦ -t),Finset.sum_powerset,card_univ,Fintype.card_fin]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sigma,Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.prod_const,card_sdiff_of_subset (mem_powersetCard.mp hs).1,
    (mem_powersetCard.mp hs).2,card_univ,Fintype.card_fin]

theorem sigma_eq (h : elementaryInvariants x = elementaryInvariants y) {p : ℕ} (hp : p ≤ n) :
    sigma p x = sigma p y := by
  cases p with
  | zero => simp [sigma]
  | succ p => exact congrFun h ⟨p,hp⟩

theorem product_eq (h : elementaryInvariants x = elementaryInvariants y) (t : ℝ) :
    (∏ i, (x i - t)) = ∏ i, (y i - t) := by
  rw [product,product]
  exact sum_congr rfl fun p hp ↦ congrArg (· * _) (sigma_eq h (Nat.le_of_lt_succ (mem_range.mp hp)))

private theorem permute_subset (s : Finset (Fin n)) (x y : Fin n → ℝ)
    (h : ∀ t : ℝ, (∏ i ∈ s, (x i - t)) = ∏ i ∈ s, (y i - t))
    (hf : ∀ i ∉ s, x i = y i) : ∃ σ : Equiv.Perm (Fin n), x = y ∘ σ := by
  induction s using Finset.induction_on generalizing y with
  | empty => exact ⟨1,funext fun i ↦ hf i (notMem_empty _)⟩
  | @insert i s hi ih =>
    have hz : (∏ j ∈ insert i s, (y j - x i)) = 0 := by
      rw [← h,prod_insert hi,sub_self,zero_mul]
    obtain ⟨j,hj,hij⟩ := prod_eq_zero_iff.mp hz
    let τ := Equiv.swap i j
    have he : x i = y (τ i) := by simpa [τ] using (sub_eq_zero.mp hij).symm
    have hm (r : Fin n) : r ∈ insert i s ↔ τ r ∈ insert i s := by
      by_cases hri : r = i
      · subst r; simp [τ,hj]
      by_cases hrj : r = j
      · subst r; simp [τ,hj]
      rw [show τ r = r from Equiv.swap_apply_of_ne_of_ne hri hrj]
    have hh (t : ℝ) (ht : t ≠ x i) :
        (∏ r ∈ s, (x r - t)) = ∏ r ∈ s, ((y ∘ τ) r - t) := by
      have h₁ : (∏ r ∈ insert i s, (x r - t)) =
          ∏ r ∈ insert i s, ((y ∘ τ) r - t) :=
        (h t).trans (Finset.prod_equiv τ hm (fun _ _ ↦ rfl)).symm
      rw [prod_insert hi,prod_insert hi,Function.comp_apply,← he] at h₁
      exact mul_left_cancel₀ (sub_ne_zero.mpr ht.symm) h₁
    have hp (t : ℝ) : (∏ r ∈ s, (x r - t)) = ∏ r ∈ s, ((y ∘ τ) r - t) := by
      by_cases ht : t = x i
      · subst t
        have hu (z : Fin n → ℝ) : Continuous (fun t ↦ ∏ r ∈ s, (z r - t)) := by fun_prop
        have hh' : (fun t ↦ ∏ r ∈ s, (x r - t)) =ᶠ[𝓝[≠] (x i)]
            (fun t ↦ ∏ r ∈ s, ((y ∘ τ) r - t)) := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact hh t ht
        exact tendsto_nhds_unique (((hu x).tendsto _).mono_left nhdsWithin_le_nhds |>.congr' hh')
          (((hu (y ∘ τ)).tendsto _).mono_left nhdsWithin_le_nhds)
      exact hh t ht
    have ht (r : Fin n) (hr : r ∉ s) : x r = (y ∘ τ) r := by
      by_cases hri : r = i
      · subst r; exact he
      have hn : r ∉ insert i s := by simp [hri,hr]
      have hrj : r ≠ j := by rintro rfl; exact hn hj
      rw [Function.comp_apply,show τ r = r from Equiv.swap_apply_of_ne_of_ne hri hrj]
      exact hf r hn
    obtain ⟨σ,hσ⟩ := ih (y ∘ τ) hp ht
    exact ⟨σ.trans τ,hσ⟩

theorem same_fiber (h : elementaryInvariants x = elementaryInvariants y) :
    ∃ σ : Equiv.Perm (Fin n), x = y ∘ σ :=
  permute_subset univ x y (product_eq h) (fun i hi ↦ (hi (mem_univ i)).elim)

end Elementary

end ParabolicCurvature
