import ParabolicCurvature.StructureCone

/-! # Strict monotonicity and differentiation of the inverse -/

noncomputable section

open Finset Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

variable {n k ℓ p : ℕ} {κ : Fin n → ℝ} {ε c : ℝ}

variable {F : (Fin n → ℝ) → ℝ}

theorem derivative_partial_sum (F : (Fin n → ℝ) → ℝ) (x v : Fin n → ℝ) :
    fderiv ℝ F x v = ∑ i, partialCurvature F x i * v i := by
  have hc : (∑ i, v i • Pi.single i (1:ℝ)) = v := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply, mul_ite]
  have hx := congrArg (fderiv ℝ F x) hc
  simp only [map_sum,map_smul,smul_eq_mul] at hx
  simpa only [partialCurvature,mul_comm] using hx.symm

theorem Assumption31i.strictMonoOn (h : Assumption31i F) : StrictMonoOn F (gammaPlus n) := by
  intro x hx y hy hxy
  let L : ℝ → Fin n → ℝ := fun t ↦ t • (y - x) + x
  have hL (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : L t ∈ gammaPlus n := by
    simpa only [L,AffineMap.lineMap_apply_module'] using
      (gammaPlus_convex n).lineMap_mem hx hy ht
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt (F ∘ L) (fderiv ℝ F (L t) (y-x)) t := by
    have hh := ((hasDerivAt_id' t).smul_const (y-x)).add_const x
    rw [one_smul] at hh
    exact ((h.smooth _ (hL t ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hh
  have hm : StrictMonoOn (F ∘ L) (Set.Icc (0:ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    intro t ht
    have he := interior_subset ht
    rw [(hd t he).deriv,derivative_partial_sum]
    obtain ⟨hl,i,hi⟩ := Pi.lt_def.mp hxy
    exact Finset.sum_pos'
      (fun j _ ↦ mul_nonneg (h.elliptic _ (hL t he) j).le (sub_nonneg.mpr (hl j)))
      ⟨i,mem_univ i,mul_pos (h.elliptic _ (hL t he) i) (sub_pos.mpr hi)⟩
  simpa [L] using hm (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one

theorem Assumption31i.inverse_smooth (h : Assumption31i F) (hκ : κ ∈ gammaPlus n) :
    ContDiffAt ℝ ∞ (inverseCurvature F) κ := by
  let I (x : Fin n → ℝ) := fun i ↦ (x i)⁻¹
  have hi : ContDiffAt ℝ ∞ I κ := contDiffAt_pi.mpr fun i ↦
    (contDiff_apply ℝ (fun _ ↦ ℝ) i).contDiffAt.inv (hκ i).ne'
  exact ((h.smooth _ (gammaPlus_inv hκ)).comp κ hi).inv (h.positive _ (gammaPlus_inv hκ)).ne'

theorem Assumption31i.inverse_partial (h : Assumption31i F) (hκ : κ ∈ gammaPlus n) (i : Fin n) :
    partialCurvature (inverseCurvature F) κ i =
      partialCurvature F (fun j ↦ (κ j)⁻¹) i / (κ i)^2 / (F (fun j ↦ (κ j)⁻¹))^2 := by
  let L := fun t j ↦ (coordLine κ i t j)⁻¹
  have hL : HasDerivAt L ((-1 / (κ i)^2) • Pi.single i (1:ℝ)) 0 := by
    apply hasDerivAt_pi.mpr
    intro j
    by_cases hj : j = i
    · subst j
      simpa [L,coordLine] using
        (((hasDerivAt_id' (0:ℝ)).const_add (κ i)).fun_inv (by simpa using (hκ i).ne'))
    simpa [L,coordLine,Pi.single_eq_of_ne hj] using hasDerivAt_const (0:ℝ) ((κ j)⁻¹)
  have he : L 0 = (fun j ↦ (κ j)⁻¹) := by simp [L]
  have hd := ((h.smooth _ (gammaPlus_inv hκ)).differentiableAt (by simp)).hasFDerivAt
  have hv := (hd.comp_hasDerivAt_of_eq _ hL he.symm).fun_inv
    (by simpa [Function.comp_def,he] using (h.positive _ (gammaPlus_inv hκ)).ne')
  have hh := (partial_line ((h.inverse_smooth hκ).differentiableAt (by simp)) i).unique hv
  rw [hh]
  simp only [Function.comp_apply,he,map_smul,smul_eq_mul,partialCurvature]
  ring

theorem Assumption31i.inverse_elliptic (h : Assumption31i F) (hκ : κ ∈ gammaPlus n) (i : Fin n) :
    0 < partialCurvature (inverseCurvature F) κ i := by
  rw [h.inverse_partial hκ]
  exact div_pos (div_pos (h.elliptic _ (gammaPlus_inv hκ) i) (pow_pos (hκ i) _))
    (pow_pos (h.positive _ (gammaPlus_inv hκ)) _)

theorem Assumption31i.inverse_euler (h : Assumption31i F) (hκ : κ ∈ gammaPlus n) :
    (∑ i, partialCurvature (inverseCurvature F) κ i * κ i) = inverseCurvature F κ := by
  let x := fun i ↦ (κ i)⁻¹
  have hx : x ∈ gammaPlus n := gammaPlus_inv hκ
  have hp := h.positive x hx
  calc
    _ = (∑ i, partialCurvature F x i * x i) / F x ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [h.inverse_partial hκ]
      have hi := hκ i
      change partialCurvature F x i / κ i ^ 2 / F x ^ 2 * κ i =
        partialCurvature F x i * (κ i)⁻¹ / F x ^ 2
      field_simp
    _ = (F x)⁻¹ := by rw [h.euler hx]; field_simp

end ParabolicCurvature
