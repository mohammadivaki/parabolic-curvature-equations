import ParabolicCurvature.StructureRoot
import ParabolicCurvature.StructureLevel

/-! # Inverse concavity of the elementary speed -/

noncomputable section

open Finset Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

variable {n k ℓ p : ℕ} {κ : Fin n → ℝ} {ε c : ℝ}

variable {x y : Fin n → ℝ} {a b : ℝ}

private theorem prod_rpow (s : Finset (Fin n)) (hx : x ∈ gammaPlus n) (a : ℝ) :
    (∏ i ∈ s, (x i) ^ a) = (∏ i ∈ s, x i) ^ a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,ih,
      Real.mul_rpow (hx i).le (Finset.prod_nonneg fun j _ ↦ (hx j).le)]

/-- Each reciprocal monomial is log-convex. -/
theorem inverse_monomial_convex (s : Finset (Fin n))
    (hx : x ∈ gammaPlus n) (hy : y ∈ gammaPlus n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    (∏ i ∈ s, ((a • x + b • y) i)⁻¹) ≤
      a * (∏ i ∈ s, (x i)⁻¹) + b * (∏ i ∈ s, (y i)⁻¹) := by
  have hp := gammaPlus_inv hx
  have hq := gammaPlus_inv hy
  have he (i : Fin n) : ((a • x + b • y) i)⁻¹ ≤ ((x i)⁻¹)^a * ((y i)⁻¹)^b := by
    rw [Real.inv_rpow (hx i).le,Real.inv_rpow (hy i).le,← mul_inv]
    exact (inv_le_inv₀ (gammaPlus_convex n hx hy ha hb hab i)
      (mul_pos (Real.rpow_pos_of_pos (hx i) a) (Real.rpow_pos_of_pos (hy i) b))).mpr
      (Real.geom_mean_le_arith_mean2_weighted ha hb (hx i).le (hy i).le hab)
  refine (Finset.prod_le_prod₀ (fun i _ ↦ (inv_pos.mpr
    (gammaPlus_convex n hx hy ha hb hab i)).le) (fun i _ ↦ he i)).trans ?_
  rw [Finset.prod_mul_distrib, prod_rpow s hp, prod_rpow s hq]
  exact Real.geom_mean_le_arith_mean2_weighted ha hb
    (Finset.prod_nonneg fun j _ ↦ (hp j).le) (Finset.prod_nonneg fun j _ ↦ (hq j).le) hab

theorem inverse_sigma_convex (k : ℕ) :
    ConvexOn ℝ (gammaPlus n) (fun x ↦ sigma k (fun i ↦ (x i)⁻¹)) := by
  refine ⟨gammaPlus_convex n,?_⟩
  intro x hx y hy a b ha hb hab
  simp only [sigma,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun s _ ↦ inverse_monomial_convex s hx hy ha hb hab

private theorem inverse_antitone (hk : 1 ≤ k) (hkn : k ≤ n)
    (hx : x ∈ gammaPlus n) (hy : y ∈ gammaPlus n)
    (hle : sigma k (fun i ↦ (x i)⁻¹) ≤ sigma k (fun i ↦ (y i)⁻¹)) :
    inverseCurvature (normalizedRoot k) y ≤ inverseCurvature (normalizedRoot k) x := by
  have h := normalizedRoot_structure_i hk hkn
  apply (inv_le_inv₀ (h.positive _ (gammaPlus_inv hy)) (h.positive _ (gammaPlus_inv hx))).mpr
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  exact Real.rpow_le_rpow (normalizedSigma_positive hkn (gammaPlus_inv hx)).le
    (div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)) (by positivity)

theorem normalizedRoot_inverse_concave (hk : 1 ≤ k) (hkn : k ≤ n) :
    ConcaveOn ℝ (gammaPlus n) (inverseCurvature (normalizedRoot k)) := by
  apply (normalizedRoot_structure_i hk hkn).inverse_concave_of_level
  intro x hx y hy hx' hy' a b ha hb hab
  have hv := gammaPlus_convex n hx hy ha hb hab
  let S (x : Fin n → ℝ) := sigma k (fun i ↦ (x i)⁻¹)
  have he : S (a • x + b • y) ≤ a * S x + b * S y :=
    (inverse_sigma_convex k).2 hx hy ha hb hab
  rcases le_total (S x) (S y) with h|h
  · rw [← hy']
    apply inverse_antitone hk hkn hv hy
    refine he.trans ?_
    calc
      _ ≤ a * S y + b * S y := by gcongr
      _ = S y := by rw [← add_mul,hab,one_mul]
  · rw [← hx']
    apply inverse_antitone hk hkn hv hx
    refine he.trans ?_
    calc
      _ ≤ a * S x + b * S x := by gcongr
      _ = S x := by rw [← add_mul,hab,one_mul]

end ParabolicCurvature
