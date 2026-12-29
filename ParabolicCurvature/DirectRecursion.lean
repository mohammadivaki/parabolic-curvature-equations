import ParabolicCurvature.DirectRatio

/-! # Adjacent elementary symmetric quotients -/

noncomputable section

open Finset Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

variable {n k ℓ p : ℕ} {κ : Fin n → ℝ} {ε c : ℝ}


namespace RatioTheory

variable {s : Finset (Fin n)} {i : Fin n}

def elem (s : Finset (Fin n)) (p : ℕ) (x : Fin n → ℝ) :=
  ∑ t ∈ s.powersetCard p, ∏ i ∈ t, x i

theorem elem_pos (hp : p ≤ s.card) (hκ : κ ∈ gammaPlus n) : 0 < elem s p κ :=
  Finset.sum_pos (fun _ _ ↦ Finset.prod_pos fun i _ ↦ hκ i) (powersetCard_nonempty.mpr hp)

@[simp] theorem elem_zero (s : Finset (Fin n)) (x : Fin n → ℝ) : elem s 0 x = 1 := by
  simp [elem]

theorem elem_succ (hi : i ∈ s) (p : ℕ) (x : Fin n → ℝ) :
    elem s (p+1) x = elem (s.erase i) (p+1) x + x i * elem (s.erase i) p x := by
  let S := (s.erase i).powersetCard p
  have he : s.powersetCard (p+1) =
      (s.erase i).powersetCard (p+1) ∪ S.image (insert i) := by
    simpa [S,insert_erase hi] using powersetCard_succ_insert (notMem_erase i s) p
  have hn {j : ℕ} {u : Finset (Fin n)} (h : u ∈ (s.erase i).powersetCard j) : i ∉ u :=
    (Finset.subset_erase.mp (mem_powersetCard.mp h).1).2
  have hd : Disjoint ((s.erase i).powersetCard (p+1)) (S.image (insert i)) := by
    rw [Finset.disjoint_left]
    intro t ht hi
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hi
    exact hn ht (mem_insert_self ..)
  have hu : Set.InjOn (insert i) (↑S : Set (Finset (Fin n))) := by
    intro t ht v hv h
    simpa only [erase_insert (hn ht),erase_insert (hn hv)] using
      congrArg (fun z : Finset (Fin n) ↦ z.erase i) h
  rw [elem,he,Finset.sum_union hd,Finset.sum_image hu,elem,elem,Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun t ht ↦ prod_insert (hn ht))

theorem sum_weighted (s : Finset (Fin n)) (p : ℕ) (x : Fin n → ℝ) :
    (∑ i ∈ s, x i * elem (s.erase i) p x) = ((p:ℝ)+1) * elem s (p+1) x := by
  let S := s.powersetCard (p+1)
  have he (i : Fin n) (hi : i ∈ s) :
      x i * elem (s.erase i) p x = ∑ t ∈ S, if i ∈ t then ∏ j ∈ t, x j else 0 := by
    have hh : (s.erase i).powersetCard (p+1) = S.filter (fun t ↦ i ∉ t) := by
      ext t
      simp [S,mem_powersetCard,subset_erase,and_assoc,and_left_comm,and_comm]
    have hm := elem_succ hi p x
    rw [eq_sub_of_add_eq' hm.symm]
    rw [elem,elem,hh,Finset.sum_filter]
    unfold S
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by by_cases h : i ∈ t <;> simp [h]
  rw [sum_congr rfl he,Finset.sum_comm,elem,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have h := mem_powersetCard.mp ht
  have hs : s.filter (fun i ↦ i ∈ t) = t := by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp fun hi ↦ h.1 hi)
  rw [← sum_filter,hs,Finset.sum_const,h.2,nsmul_eq_mul,Nat.cast_succ]

def ratio (s : Finset (Fin n)) (p : ℕ) (x : Fin n → ℝ) :=
  elem s (p+1) x / elem s p x

theorem ratio_pos (hp : p < s.card) (hκ : κ ∈ gammaPlus n) : 0 < ratio s p κ :=
  div_pos (elem_pos hp hκ) (elem_pos hp.le hκ)

theorem ratio_zero (s : Finset (Fin n)) (x : Fin n → ℝ) : ratio s 0 x = ∑ i ∈ s, x i := by
  simpa [ratio] using (sum_weighted s 0 x).symm

def harmonic (x y : ℝ) := x*y/(x+y)

theorem ratio_step (hp : p+1 < s.card) (hκ : κ ∈ gammaPlus n) :
    ((p:ℝ)+2) * ratio s (p+1) κ =
      ∑ i ∈ s, harmonic (κ i) (ratio (s.erase i) p κ) := by
  have he := sum_weighted s (p+1) κ
  rw [Nat.cast_succ,add_assoc,one_add_one_eq_two] at he
  rw [ratio,← mul_div_assoc,← he,Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hn : p < (s.erase i).card := by rw [card_erase_of_mem hi]; omega
  have hd := elem_pos hn.le hκ
  rw [elem_succ hi p,harmonic,ratio]
  have hh : κ i + elem (s.erase i) (p+1) κ / elem (s.erase i) p κ =
      (elem (s.erase i) (p+1) κ + κ i * elem (s.erase i) p κ) / elem (s.erase i) p κ := by
    rw [add_div,mul_div_cancel_right₀ _ hd.ne',add_comm]
  rw [hh,← mul_div_assoc,div_div_div_cancel_right₀ hd.ne']

end RatioTheory

end ParabolicCurvature
