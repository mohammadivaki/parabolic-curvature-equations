import ParabolicCurvature.QuotientSigma

/-! # Smoothness and differentiation in a coordinate direction -/

noncomputable section

open Finset Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

variable {n k ℓ p : ℕ} {κ : Fin n → ℝ} {ε c : ℝ}

theorem sigma_smooth (n p : ℕ) : ContDiff ℝ ∞ (sigma (n:=n) p) := by
  unfold sigma
  exact ContDiff.sum fun _ _ ↦ contDiff_prod fun i _ ↦ contDiff_apply ℝ _ i

theorem scaled_smooth (hk : k ≤ n) (hℓ : ℓ ≤ n) (hc : 0 < c)
    (hκ : κ ∈ gammaPlus n) : ContDiffAt ℝ ∞ (scaledQuotient k ℓ c) κ := by
  have h := (sigma_smooth n ℓ).contDiffAt.div (sigma_smooth n k).contDiffAt
    (sigma_pos hk hκ).ne'
  exact ((contDiffAt_const (c:=c)).mul h).rpow_const_of_ne
    (mul_pos hc (div_pos (sigma_pos hℓ hκ) (sigma_pos hk hκ))).ne'

theorem quotient_smooth (hk : k ≤ n) (hℓ : ℓ ≤ n) :
    ContDiffOn ℝ ∞ (quotient k ℓ) (gammaPlus n) := by
  rw [quotient_scaled]
  exact fun _ hκ ↦ (scaled_smooth hk hℓ one_pos hκ).contDiffWithinAt

theorem normalizedQuotient_smooth (hk : k ≤ n) (hℓ : ℓ ≤ n) :
    ContDiffOn ℝ ∞ (normalizedQuotient k ℓ) (gammaPlus n) := by
  rw [normalizedQuotient_scaled]
  have hc : 0 < (n.choose k:ℝ) / n.choose ℓ :=
    div_pos (by exact_mod_cast Nat.choose_pos hk) (by exact_mod_cast Nat.choose_pos hℓ)
  exact fun _ hκ ↦ (scaled_smooth hk hℓ hc hκ).contDiffWithinAt

def coordLine (κ : Fin n → ℝ) (i : Fin n) (t : ℝ) := κ + t • Pi.single i (1:ℝ)

@[simp] theorem coordLine_zero (κ : Fin n → ℝ) (i : Fin n) : coordLine κ i 0 = κ := by
  simp [coordLine]

theorem partial_line {F : (Fin n → ℝ) → ℝ} (hf : DifferentiableAt ℝ F κ) (i : Fin n) :
    HasDerivAt (fun t ↦ F (coordLine κ i t)) (partialCurvature F κ i) 0 := by
  have hd : HasDerivAt (coordLine κ i) (Pi.single i (1:ℝ)) 0 := by
    have hh := ((hasDerivAt_id' (0:ℝ)).smul_const (Pi.single i (1:ℝ))).const_add κ
    rw [one_smul] at hh
    exact hh
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq _ hd (coordLine_zero κ i).symm

theorem omit_line (p : ℕ) (κ : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    sigmaOmit p (coordLine κ i t) i = sigmaOmit p κ i := by
  refine Finset.sum_congr rfl fun s hs ↦ Finset.prod_congr rfl fun j hj ↦ ?_
  have h : j ≠ i := by rintro rfl; exact omit_mem hs hj
  simp [coordLine,Pi.single_eq_of_ne h]

theorem sigma_deriv (hp : 1 ≤ p) (κ : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t ↦ sigma p (coordLine κ i t)) (sigmaOmit (p-1) κ i) 0 := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  have he (t : ℝ) : sigma (p+1) (coordLine κ i t) =
      sigmaOmit (p+1) κ i + (κ i + t) * sigmaOmit p κ i := by
    rw [sigma_succ _ _ i,omit_line,omit_line]
    simp [coordLine]
  simp_rw [he]
  have hd := (((hasDerivAt_id' (0:ℝ)).const_add (κ i)).mul_const
    (sigmaOmit p κ i)).const_add (sigmaOmit (p+1) κ i)
  rw [one_mul] at hd
  exact hd

theorem sigma_partial (hp : 1 ≤ p) (κ : Fin n → ℝ) (i : Fin n) :
    partialCurvature (sigma p) κ i = sigmaOmit (p-1) κ i :=
  (partial_line ((sigma_smooth n p).differentiable (by simp) κ) i).unique (sigma_deriv hp κ i)

/-- The derivative of the positive root of a quotient. -/
theorem scaled_partial (hk : 1 ≤ k) (hkl : k < ℓ) (hℓ : ℓ ≤ n) (hc : 0 < c)
    (hκ : κ ∈ gammaPlus n) (i : Fin n) :
    ((ℓ-k:ℕ):ℝ) * partialCurvature (scaledQuotient k ℓ c) κ i =
      scaledQuotient k ℓ c κ *
        (sigmaOmit (ℓ-1) κ i / sigma ℓ κ - sigmaOmit (k-1) κ i / sigma k κ) := by
  have hkn := hkl.le.trans hℓ
  have hl := sigma_pos hℓ hκ
  have hm := sigma_pos hkn hκ
  have hv := mul_pos hc (div_pos hl hm)
  have he : 0 < ((ℓ-k:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkl
  have hd := ((sigma_deriv (hk.trans hkl.le) κ i).fun_div (sigma_deriv hk κ i)
    (by simpa using hm.ne')).const_mul c
  have hj := hd.rpow_const (p:=((ℓ-k:ℕ):ℝ)⁻¹) (Or.inl (by simpa using hv.ne'))
  have hh := (partial_line ((scaled_smooth hkn hℓ hc hκ).differentiableAt (by simp)) i).unique hj
  simp only [coordLine_zero,Real.rpow_sub_one hv.ne'] at hh
  rw [hh,scaledQuotient]
  field_simp

end ParabolicCurvature
