import ParabolicCurvature.QuotientDefs

/-! # The coordinate decomposition (3.9) and the two counting identities -/

noncomputable section

open Finset Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

variable {n k ℓ p : ℕ} {κ : Fin n → ℝ} {ε c : ℝ}

theorem sigma_pos (hp : p ≤ n) (hκ : κ ∈ gammaPlus n) : 0 < sigma p κ := by
  apply Finset.sum_pos
  · exact fun _ _ ↦ Finset.prod_pos fun i _ ↦ hκ i
  · simpa using hp

theorem sigma_nonneg (p : ℕ) (hκ : κ ∈ gammaPlus n) : 0 ≤ sigma p κ :=
  Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun i _ ↦ (hκ i).le

theorem sigmaOmit_nonneg (p : ℕ) (hκ : κ ∈ gammaPlus n) (i : Fin n) :
    0 ≤ sigmaOmit p κ i :=
  Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun j _ ↦ (hκ j).le

theorem omit_mem {s : Finset (Fin n)} {i : Fin n}
    (hs : s ∈ (univ.erase i).powersetCard p) : i ∉ s :=
  (Finset.subset_erase.mp (mem_powersetCard.mp hs).1).2

/-- Equation (3.9). Split the monomials according to whether they contain κᵢ. -/
theorem sigma_succ (p : ℕ) (κ : Fin n → ℝ) (i : Fin n) :
    sigma (p+1) κ = sigmaOmit (p+1) κ i + κ i * sigmaOmit p κ i := by
  let S := (univ.erase i).powersetCard p
  have he : (univ : Finset (Fin n)).powersetCard (p+1) =
      (univ.erase i).powersetCard (p+1) ∪ S.image (insert i) := by
    simpa [S] using powersetCard_succ_insert (notMem_erase i univ) p
  have hd : Disjoint ((univ.erase i).powersetCard (p+1)) (S.image (insert i)) := by
    rw [Finset.disjoint_left]
    intro s hs hi
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hi
    exact omit_mem hs (mem_insert_self ..)
  have hi : Set.InjOn (insert i) (↑S : Set (Finset (Fin n))) := by
    intro s hs t ht h
    simpa only [erase_insert (omit_mem hs),erase_insert (omit_mem ht)] using
      congrArg (fun z : Finset (Fin n) ↦ z.erase i) h
  rw [sigma, he, Finset.sum_union hd, Finset.sum_image hi, sigmaOmit, sigmaOmit, Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun s hs ↦ prod_insert (omit_mem hs))

theorem sum_omit (p : ℕ) (κ : Fin n → ℝ) :
    (∑ i, sigmaOmit p κ i) = ((n-p:ℕ):ℝ) * sigma p κ := by
  let S := (univ : Finset (Fin n)).powersetCard p
  have h (i : Fin n) : (univ.erase i).powersetCard p = S.filter (fun s ↦ i ∉ s) := by
    ext s
    simp [S,mem_powersetCard,subset_erase,and_comm]
  simp only [sigmaOmit,h,Finset.sum_filter]
  rw [Finset.sum_comm, sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have he : (univ.filter fun i : Fin n ↦ i ∉ s) = Finset.univ \ s := by ext; simp
  rw [← Finset.sum_filter, he, sum_const, card_sdiff_of_subset (Finset.subset_univ _),
    (mem_powersetCard.mp hs).2,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem sum_weighted_omit (p : ℕ) (κ : Fin n → ℝ) :
    (∑ i, κ i * sigmaOmit p κ i) = (p+1:ℝ) * sigma (p+1) κ := by
  have he (i : Fin n) : κ i * sigmaOmit p κ i = sigma (p+1) κ - sigmaOmit (p+1) κ i :=
    eq_sub_of_add_eq' (sigma_succ p κ i).symm
  simp only [he,Finset.sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_omit]
  by_cases hp : p+1 ≤ n
  · rw [Nat.cast_sub hp,Nat.cast_add,Nat.cast_one]
    ring
  · have hz : sigma (p+1) κ = 0 := by
      rw [sigma,powersetCard_eq_empty.mpr (by simpa using not_le.mp hp),sum_empty]
    simp [hz]

end ParabolicCurvature
