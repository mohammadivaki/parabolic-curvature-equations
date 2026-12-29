import ParabolicCurvature.DirectMean
import Mathlib.Analysis.Convex.Deriv

/-! # Concavity and ellipticity of arbitrary elementary symmetric quotients -/

noncomputable section

open Finset Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

variable {n k ℓ p : ℕ} {κ : Fin n → ℝ} {ε c : ℝ}


namespace RatioTheory

theorem ratio_product (h : k+p ≤ n) (hκ : κ ∈ gammaPlus n) :
    (∏ j ∈ Finset.range p, ratio univ (k+j) κ) = sigma (k+p) κ / sigma k κ := by
  induction p with
  | zero =>
    simp [div_self (sigma_pos (show k ≤ n by omega) hκ).ne']
  | succ p ih =>
    rw [Finset.prod_range_succ,ih (by omega)]
    change sigma (k+p) κ / sigma k κ * (sigma (k+p+1) κ / sigma (k+p) κ) = _
    rw [mul_comm,div_mul_div_cancel₀ (sigma_pos (show k+p ≤ n by omega) hκ).ne']
    rfl

theorem quotient_mean (hkl : k < ℓ) (hℓ : ℓ ≤ n) (hκ : κ ∈ gammaPlus n) :
    quotient k ℓ κ = mean (Finset.range (ℓ-k)) (fun j ↦ ratio univ (k+j)) κ := by
  rw [mean,ratio_product (show k+(ℓ-k) ≤ n by omega) hκ,Nat.add_sub_of_le hkl.le,
    card_range,quotient]

theorem ratio_index (hℓ : ℓ ≤ n) {j : ℕ} (hj : j ∈ Finset.range (ℓ-k)) :
    k+j < (univ : Finset (Fin n)).card := by
  rw [card_univ,Fintype.card_fin]
  rw [Finset.mem_range] at hj
  omega

end RatioTheory

open RatioTheory

theorem quotient_concave (hkl : k < ℓ) (hℓ : ℓ ≤ n) :
    ConcaveOn ℝ (gammaPlus n) (quotient k ℓ) := by
  have hm := mean_concave (n:=n) (s:=Finset.range (ℓ-k))
    (u:=fun j ↦ ratio univ (k+j)) ⟨0,mem_range.mpr (by omega)⟩
    (fun _ hj _ hx ↦ ratio_pos (ratio_index hℓ hj) hx)
    (fun _ hj ↦ ratio_concave (ratio_index hℓ hj))
  exact hm.congr fun _ hx ↦ (quotient_mean hkl hℓ hx).symm

theorem normalizedRatio_concave (hkl : k < ℓ) (hℓ : ℓ ≤ n) :
    ConcaveOn ℝ (gammaPlus n) (normalizedRatio k ℓ) := by
  have hc := (quotient_concave hkl hℓ).smul
    (Real.rpow_pos_of_pos (ratioScale_pos hkl hℓ) (((ℓ-k:ℕ):ℝ)⁻¹)).le
  exact hc.congr fun _ hx ↦ (normalizedRatio_mul hkl hℓ hx).symm

theorem normalizedRatio_increase (hkl : k < ℓ) (hℓ : ℓ ≤ n)
    {x y : Fin n → ℝ} (hx : x ∈ gammaPlus n) (hy : y ∈ gammaPlus n)
    (hle : x ≤ y) {i : Fin n} (hlt : x i < y i) :
    normalizedRatio k ℓ x < normalizedRatio k ℓ y := by
  rw [normalizedRatio_mul hkl hℓ hx,normalizedRatio_mul hkl hℓ hy,
    quotient_mean hkl hℓ hx,quotient_mean hkl hℓ hy,mean,mean]
  apply mul_lt_mul_of_pos_left _ (Real.rpow_pos_of_pos (ratioScale_pos hkl hℓ) _)
  have he : (Finset.range (ℓ-k)).Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  have hn := card_pos.mpr he
  apply Real.rpow_lt_rpow _ _ (by positivity)
  · exact (prod_pos fun j hj ↦ ratio_pos (ratio_index hℓ hj) hx).le
  exact Finset.prod_lt_prod_of_nonempty₀ (fun _ hj ↦ ratio_pos (ratio_index hℓ hj) hx)
    (fun _ hj ↦ (ratio_monotone (ratio_index hℓ hj) hx hy hle).2 ⟨i,mem_univ _,hlt⟩) he

theorem normalizedRatio_partial_pos (hkl : k < ℓ) (hℓ : ℓ ≤ n)
    (hκ : κ ∈ gammaPlus n) (i : Fin n) : 0 < partialCurvature (normalizedRatio k ℓ) κ i := by
  let f := normalizedRatio (n:=n) k ℓ
  have hl (t : ℝ) (ht : t ∈ Ici (0:ℝ)) : κ ≤ coordLine κ i t := by
    intro j
    simp [coordLine,Pi.single_apply]
    split <;> simp [show 0 ≤ t from ht]
  have hp (t : ℝ) (ht : t ∈ Ici (0:ℝ)) : coordLine κ i t ∈ gammaPlus n :=
    fun j ↦ (hκ j).trans_le (hl t ht j)
  have hc : ConcaveOn ℝ (Ici (0:ℝ)) (fun t ↦ f (coordLine κ i t)) := by
    refine ⟨convex_Ici _,?_⟩
    intro x hx y hy a b ha hb hab
    have hh := (normalizedRatio_concave hkl hℓ).2 (hp x hx) (hp y hy) ha hb hab
    rw [show a • coordLine κ i x + b • coordLine κ i y = coordLine κ i (a • x + b • y) by
      simp only [coordLine,smul_add,add_smul,smul_smul,smul_eq_mul]
      rw [add_add_add_comm,← add_smul,hab,one_smul]] at hh
    exact hh
  have hs := hc.slope_le_of_hasDerivAt (x:=0) (y:=1) (by simp) (by simp) zero_lt_one
    (partial_line ((normalizedRatio_smooth hkl hℓ hκ).differentiableAt (by simp)) i)
  apply lt_of_lt_of_le _ hs
  rw [slope_def_field]
  simp only [coordLine_zero,sub_zero,div_one,sub_pos]
  exact normalizedRatio_increase hkl hℓ hκ (hp 1 (by simp)) (hl 1 (by simp))
    (i:=i) (by simp [coordLine])


end ParabolicCurvature
