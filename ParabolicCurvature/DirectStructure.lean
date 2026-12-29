import ParabolicCurvature.Quotient
import ChristoffelMinkowski.Radii

/-! # Assumption 3.9 for the quotients in Remark 3.15 -/

noncomputable section

open Finset Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

variable {n k ℓ p : ℕ} {κ : Fin n → ℝ} {ε c : ℝ}


structure Assumption39 (F : (Fin n → ℝ) → ℝ) : Prop extends Assumption31i F where
  concave : ConcaveOn ℝ (gammaPlus n) F
  inverse_concave : ConcaveOn ℝ (gammaPlus n) (inverseCurvature F)

theorem normalizedRatio_structure_i (hkl : k < ℓ) (hℓ : ℓ ≤ n) :
    Assumption31i (normalizedRatio (n:=n) k ℓ) := by
  refine ⟨fun _ hx ↦ normalizedRatio_smooth hkl hℓ hx,fun _ hx ↦ normalizedRatio_pos hkl hℓ hx,
    fun _ hx ↦ normalizedRatio_partial_pos hkl hℓ hx,
    fun _ hx _ ht ↦ normalizedRatio_homogeneous hkl hℓ hx ht,?_,?_⟩
  · have hh (m : ℕ) (hm : m ≤ n) : normalizedSigma m (fun _ : Fin n ↦ 1) = 1 := by
      rw [normalizedSigma,sigma_one,div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne')]
    rw [normalizedRatio,normalizedQuotient,hh ℓ hℓ,hh k (hkl.le.trans hℓ),div_one,
      Real.one_rpow,mul_one]
  intro x _ σ
  simp only [normalizedRatio,normalizedQuotient,normalizedSigma,sigma_symmetric]

theorem normalizedRatio_inverse_eq (hkl : k < ℓ) (hℓ : ℓ ≤ n) (hκ : κ ∈ gammaPlus n) :
    inverseCurvature (normalizedRatio k ℓ) κ =
      ((ratioScale n k ℓ)^(((ℓ-k:ℕ):ℝ)⁻¹))⁻¹ * quotient (n-ℓ) (n-k) κ := by
  have he {m : ℕ} (hm : m ≤ n) :
      sigma m (fun i ↦ (κ i)⁻¹) = sigma (n-m) κ / sigma n κ :=
    (eq_div_iff (sigma_pos le_rfl hκ).ne').mpr (ChristoffelMinkowski.pk_inv_mul_top hm hκ)
  have hd := div_pos (sigma_pos (Nat.sub_le n ℓ) hκ) (sigma_pos (Nat.sub_le n k) hκ)
  rw [inverseCurvature,normalizedRatio_mul hkl hℓ (gammaPlus_inv hκ),quotient,
    he hℓ,he (hkl.le.trans hℓ),div_div_div_cancel_right₀ (sigma_pos le_rfl hκ).ne',
    mul_inv,← Real.inv_rpow hd.le,inv_div,quotient,show n-k-(n-ℓ) = ℓ-k by omega]

theorem normalizedRatio_inverse_concave (hkl : k < ℓ) (hℓ : ℓ ≤ n) :
    ConcaveOn ℝ (gammaPlus n) (inverseCurvature (normalizedRatio k ℓ)) := by
  have hc := (quotient_concave (show n-ℓ < n-k by omega) (Nat.sub_le n k)).smul
    (inv_pos.mpr (Real.rpow_pos_of_pos (ratioScale_pos hkl hℓ) (((ℓ-k:ℕ):ℝ)⁻¹))).le
  exact hc.congr fun _ hx ↦ (normalizedRatio_inverse_eq hkl hℓ hx).symm

theorem normalizedRatio_structure (hkl : k < ℓ) (hℓ : ℓ ≤ n) :
    Assumption39 (normalizedRatio (n:=n) k ℓ) :=
  ⟨normalizedRatio_structure_i hkl hℓ,normalizedRatio_concave hkl hℓ,
    normalizedRatio_inverse_concave hkl hℓ⟩

theorem normalizedRatio_mem_lambda (hk : 1 ≤ k) (hkl : k < ℓ) (hℓ : ℓ ≤ n) :
    Lambda (normalizedRatio (n:=n) k ℓ) := by
  let c := (ratioScale n k ℓ)^(((ℓ-k:ℕ):ℝ)⁻¹)
  let γ := ((ℓ-k:ℕ):ℝ)+1
  have hc : 0 < c := Real.rpow_pos_of_pos (ratioScale_pos hkl hℓ) _
  refine ⟨γ,fun ε hε ↦ ?_⟩
  obtain ⟨C,hC,h⟩ := lemma_3_14 hk hkl hℓ ε hε
  refine ⟨c * C / c^γ,by positivity,fun x hx i ↦ ?_⟩
  have hd := ((quotient_smooth (hkl.le.trans hℓ) hℓ).contDiffAt
    ((gammaPlus_open n).mem_nhds hx.1)).differentiableAt (by simp)
  have he : normalizedRatio k ℓ =ᶠ[𝓝 x] fun y => c * quotient k ℓ y :=
    ((gammaPlus_open n).eventually_mem hx.1).mono fun _ hy => normalizedRatio_mul hkl hℓ hy
  have hq : 0 < quotient k ℓ x := by
    rw [quotient_scaled]
    exact scaled_positive (hkl.le.trans hℓ) hℓ one_pos hx.1
  have hp : partialCurvature (normalizedRatio k ℓ) x i = c * partialCurvature (quotient k ℓ) x i := by
    rw [partialCurvature,he.fderiv_eq,(hd.hasFDerivAt.const_mul c).fderiv]
    rfl
  rw [hp,he.self_of_nhds,Real.mul_rpow hc.le hq.le,← mul_assoc,div_mul_cancel₀ _ (Real.rpow_pos_of_pos hc γ).ne',
    mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x hx i) hc.le

end ParabolicCurvature
