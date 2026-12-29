import ParabolicCurvature.Quotient
import ParabolicCurvature.Structure

/-! # The quotient in Remark 3.15 with the normalization of Assumption 3.9 -/

noncomputable section

open Finset Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

variable {n k ℓ p : ℕ} {κ : Fin n → ℝ} {ε c : ℝ}


def normalizedRatio (k ℓ : ℕ) (κ : Fin n → ℝ) :=
  (n:ℝ) * normalizedQuotient k ℓ κ

def ratioScale (n k ℓ : ℕ) :=
  (n:ℝ)^(ℓ-k) * ((n.choose k:ℝ) / n.choose ℓ)

theorem ratioScale_pos (hkl : k < ℓ) (hℓ : ℓ ≤ n) : 0 < ratioScale n k ℓ := by
  have hn : 0 < n := by omega
  exact mul_pos (pow_pos (by positivity) _) (div_pos
    (by exact_mod_cast Nat.choose_pos (hkl.le.trans hℓ)) (by exact_mod_cast Nat.choose_pos hℓ))

theorem normalizedRatio_eq_scaled (hkl : k < ℓ) (hℓ : ℓ ≤ n) (hκ : κ ∈ gammaPlus n) :
    normalizedRatio k ℓ κ = scaledQuotient k ℓ (ratioScale n k ℓ) κ := by
  have hp := sigma_pos (hkl.le.trans hℓ) hκ
  have hq := sigma_pos hℓ hκ
  have hd : 0 < (n.choose k:ℝ) / n.choose ℓ := div_pos
    (by exact_mod_cast Nat.choose_pos (hkl.le.trans hℓ)) (by exact_mod_cast Nat.choose_pos hℓ)
  rw [normalizedRatio,normalizedQuotient_scaled,scaledQuotient,scaledQuotient,ratioScale,
    mul_assoc ((n:ℝ)^(ℓ-k)),Real.mul_rpow (pow_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) (ℓ-k)) (by positivity),
    Real.pow_rpow_inv_natCast (Nat.cast_nonneg n) (by omega)]

theorem normalizedRatio_mul (hkl : k < ℓ) (hℓ : ℓ ≤ n) (hκ : κ ∈ gammaPlus n) :
    normalizedRatio k ℓ κ = (ratioScale n k ℓ)^(((ℓ-k:ℕ):ℝ)⁻¹) * quotient k ℓ κ := by
  rw [normalizedRatio_eq_scaled hkl hℓ hκ,scaledQuotient,quotient,
    Real.mul_rpow (ratioScale_pos hkl hℓ).le
      (div_pos (sigma_pos hℓ hκ) (sigma_pos (hkl.le.trans hℓ) hκ)).le]

theorem normalizedRatio_near (hkl : k < ℓ) (hℓ : ℓ ≤ n) (hκ : κ ∈ gammaPlus n) :
    normalizedRatio k ℓ =ᶠ[𝓝 κ] scaledQuotient k ℓ (ratioScale n k ℓ) := by
  filter_upwards [(gammaPlus_open n).eventually_mem hκ] with _ hx
  exact normalizedRatio_eq_scaled hkl hℓ hx

theorem normalizedRatio_smooth (hkl : k < ℓ) (hℓ : ℓ ≤ n) (hκ : κ ∈ gammaPlus n) :
    ContDiffAt ℝ ∞ (normalizedRatio k ℓ) κ :=
  (scaled_smooth (hkl.le.trans hℓ) hℓ (ratioScale_pos hkl hℓ) hκ).congr_of_eventuallyEq
    (normalizedRatio_near hkl hℓ hκ)

theorem normalizedRatio_pos (hkl : k < ℓ) (hℓ : ℓ ≤ n) (hκ : κ ∈ gammaPlus n) :
    0 < normalizedRatio k ℓ κ := by
  rw [normalizedRatio_eq_scaled hkl hℓ hκ,scaledQuotient]
  exact Real.rpow_pos_of_pos (mul_pos (ratioScale_pos hkl hℓ)
    (div_pos (sigma_pos hℓ hκ) (sigma_pos (hkl.le.trans hℓ) hκ))) _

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

theorem normalizedRatio_homogeneous (hkl : k < ℓ) (hℓ : ℓ ≤ n) (hκ : κ ∈ gammaPlus n)
    (hc : 0 < c) : normalizedRatio k ℓ (c • κ) = c * normalizedRatio k ℓ κ := by
  have he : sigma ℓ (c • κ) / sigma k (c • κ) =
      c^(ℓ-k) * (sigma ℓ κ / sigma k κ) := by
    rw [sigma_homogeneous,sigma_homogeneous,show c^ℓ = c^(ℓ-k) * c^k by rw [← pow_add,Nat.sub_add_cancel hkl.le]]
    field_simp
  rw [normalizedRatio_eq_scaled hkl hℓ (gammaPlus_smul hκ hc),
    normalizedRatio_eq_scaled hkl hℓ hκ,scaledQuotient,scaledQuotient,he,
    mul_left_comm (ratioScale n k ℓ) (c^(ℓ-k)),Real.mul_rpow (pow_pos hc _).le
      (mul_pos (ratioScale_pos hkl hℓ) (div_pos (sigma_pos hℓ hκ)
        (sigma_pos (hkl.le.trans hℓ) hκ))).le,Real.pow_rpow_inv_natCast hc.le (by omega)]

end ParabolicCurvature
