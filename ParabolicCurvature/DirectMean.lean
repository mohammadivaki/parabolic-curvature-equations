import ParabolicCurvature.DirectAdjacent

/-! # Concavity of a geometric mean of positive concave functions -/

noncomputable section

open Finset Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

variable {n k ℓ p : ℕ} {κ : Fin n → ℝ} {ε c : ℝ}


namespace RatioTheory

private theorem product_rpow {s : Finset ℕ} {u : ℕ → ℝ}
    (hu : ∀ i ∈ s, 0 < u i) (a : ℝ) :
    (∏ i ∈ s, (u i)^a) = (∏ i ∈ s, u i)^a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hh : ∀ j ∈ s, 0 < u j := fun j hj ↦ hu j (mem_insert_of_mem hj)
    rw [prod_insert hi,prod_insert hi,ih hh,
      Real.mul_rpow (hu i (mem_insert_self ..)).le (Finset.prod_pos hh).le]

def mean (s : Finset ℕ) (u : ℕ → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :=
  (∏ i ∈ s, u i x)^((s.card:ℝ)⁻¹)

theorem mean_concave {s : Finset ℕ} (hs : s.Nonempty) {u : ℕ → (Fin n → ℝ) → ℝ}
    (hu : ∀ i ∈ s, ∀ x ∈ gammaPlus n, 0 < u i x)
    (hc : ∀ i ∈ s, ConcaveOn ℝ (gammaPlus n) (u i)) :
    ConcaveOn ℝ (gammaPlus n) (mean s u) := by
  have hn := (card_pos.mpr hs).ne'
  let m := mean s u
  have hp (x : Fin n → ℝ) (hx : x ∈ gammaPlus n) : 0 < m x :=
    Real.rpow_pos_of_pos (Finset.prod_pos fun i hi ↦ hu i hi x hx) _
  have he (x : Fin n → ℝ) (hx : x ∈ gammaPlus n) (r : ℝ) :
      (∏ i ∈ s, (u i x / m x)^r) = 1 := by
    have hh : ∀ i ∈ s, 0 < u i x / m x := fun i hi ↦ div_pos (hu i hi x hx) (hp x hx)
    have h := Finset.prod_pos fun i hi ↦ hu i hi x hx
    rw [product_rpow hh,Finset.prod_div_distrib,Finset.prod_const,
      show m x ^ s.card = _ from Real.rpow_inv_natCast_pow h.le hn,div_self h.ne',Real.one_rpow]
  refine ⟨gammaPlus_convex n,?_⟩
  intro x hx y hy a b ha hb hab
  let d := a * m x + b * m y
  have hx' := hp x hx
  have hy' := hp y hy
  have hd : 0 < d := by
    rcases ha.eq_or_lt with h|h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx'.le) (mul_pos (by linarith) hy')
    exact add_pos_of_pos_of_nonneg (mul_pos h hx') (mul_nonneg hb hy'.le)
  let α := a*m x/d
  let β := b*m y/d
  have ha' : 0 ≤ α := by unfold α; positivity
  have hb' : 0 ≤ β := by unfold β; positivity
  have hab' : α + β = 1 := by unfold α β; rw [← add_div]; exact div_self hd.ne'
  have hw (i : ℕ) (hi : i ∈ s) :
      (u i x / m x)^α * (u i y / m y)^β ≤ u i (a • x + b • y) / d := by
    have h := (hc i hi).2 hx hy ha hb hab
    refine (Real.geom_mean_le_arith_mean2_weighted ha' hb'
      (div_pos (hu i hi _ hx) hx').le (div_pos (hu i hi _ hy) hy').le hab').trans ?_
    have he' : α * (u i x / m x) + β * (u i y / m y) = (a * u i x + b * u i y) / d := by
      unfold α β
      field_simp
    rw [he']
    exact div_le_div_of_nonneg_right h hd.le
  have hh := Finset.prod_le_prod₀ (s:=s)
    (fun i hi ↦ (mul_pos (Real.rpow_pos_of_pos (div_pos (hu i hi _ hx) hx') α)
      (Real.rpow_pos_of_pos (div_pos (hu i hi _ hy) hy') β)).le) hw
  rw [Finset.prod_mul_distrib,he x hx,he y hy,one_mul,Finset.prod_div_distrib,Finset.prod_const,
    le_div_iff₀ (pow_pos hd _),one_mul] at hh
  exact (Real.pow_rpow_inv_natCast hd.le hn).symm.trans_le
    (Real.rpow_le_rpow (pow_pos hd _).le hh (by positivity))

end RatioTheory

end ParabolicCurvature
