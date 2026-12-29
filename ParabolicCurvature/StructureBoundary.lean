import ParabolicCurvature.StructureRoot

/-! # Boundary limit of the inverse curvature function -/

noncomputable section

open Finset Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

variable {n k ℓ p : ℕ} {κ : Fin n → ℝ} {ε c : ℝ}

theorem gammaPlus_boundary_zero {x : Fin n → ℝ} (hx : x ∈ frontier (gammaPlus n)) :
    ∃ i, x i = 0 := by
  have hh : x ∉ gammaPlus n := by
    rw [← (gammaPlus_open n).interior_eq]
    exact hx.2
  by_contra! h
  apply hh
  intro i
  have hn : 0 ≤ x i :=
    le_on_closure (s := gammaPlus n) (f := fun _ ↦ 0) (g := fun y ↦ y i)
      (fun _ hy ↦ (hy i).le) continuousOn_const (continuous_apply i).continuousOn hx.1
  exact hn.lt_of_ne (h i).symm

theorem powersetCard_through (hk : 1 ≤ k) (hkn : k ≤ n) (i : Fin n) :
    ∃ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, i ∈ s := by
  have he : (((Finset.univ : Finset (Fin n)).erase i).powersetCard (k-1)).Nonempty := by
    rw [powersetCard_nonempty,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    omega
  obtain ⟨s,hs⟩ := he
  refine ⟨insert i s, mem_powersetCard.mpr ⟨subset_univ _,?_⟩, mem_insert_self _ _⟩
  rw [card_insert_of_notMem (omit_mem hs), (mem_powersetCard.mp hs).2]
  omega

/-- Keeping a single monomial in the reciprocal sum gives an upper bound
which vanishes whenever any one of the selected coordinates vanishes. -/
theorem inverse_normalizedSigma_le {s : Finset (Fin n)}
    (hs : s ∈ (Finset.univ : Finset (Fin n)).powersetCard k) (hκ : κ ∈ gammaPlus n) :
    (normalizedSigma k (fun i ↦ (κ i)⁻¹))⁻¹ ≤ (n.choose k:ℝ) * ∏ j ∈ s, κ j := by
  have he : (∏ j ∈ s, κ j)⁻¹ ≤ sigma k (fun i ↦ (κ i)⁻¹) := by
    rw [← prod_inv_distrib]
    exact Finset.single_le_sum (f:=fun t ↦ ∏ j ∈ t, (κ j)⁻¹)
      (fun _ _ ↦ Finset.prod_nonneg fun j _ ↦ (inv_pos.mpr (hκ j)).le) hs
  have hv : 0 < (∏ j ∈ s, κ j)⁻¹ := inv_pos.mpr (Finset.prod_pos fun i _ ↦ hκ i)
  rw [normalizedSigma,inv_div,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simpa only [inv_inv] using (inv_le_inv₀ (hv.trans_le he) hv).mpr he

theorem normalizedRoot_inverse_boundary (hk : 1 ≤ k) (hkn : k ≤ n)
    {x : Fin n → ℝ} (hx : x ∈ frontier (gammaPlus n)) :
    Tendsto (inverseCurvature (normalizedRoot k)) (𝓝[gammaPlus n] x) (𝓝 0) := by
  obtain ⟨i,hi⟩ := gammaPlus_boundary_zero hx
  obtain ⟨s,hs,his⟩ := powersetCard_through hk hkn i
  let G (y : Fin n → ℝ) := (n:ℝ)⁻¹ * ((n.choose k:ℝ) * ∏ j ∈ s, y j)^((k:ℝ)⁻¹)
  have hc : Continuous G := by
    unfold G
    exact continuous_const.mul (Continuous.rpow_const (by fun_prop)
      (fun _ ↦ Or.inr (by positivity)))
  have hz : G x = 0 := by
    unfold G
    rw [Finset.prod_eq_zero his hi,mul_zero, Real.zero_rpow (by positivity),mul_zero]
  have ht := hc.continuousWithinAt (x := x) (s := gammaPlus n) |>.tendsto
  rw [hz] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact ((normalizedRoot_structure_i hk hkn).inverse_positive hy).le
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hv := normalizedSigma_positive hkn (gammaPlus_inv hy)
  rw [inverseCurvature,normalizedRoot,mul_inv,← Real.inv_rpow hv.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (inv_pos.mpr hv).le
    (inverse_normalizedSigma_le hs hy) (by positivity)) (by positivity)

end ParabolicCurvature
