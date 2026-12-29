import ParabolicCurvature.StructureCone

/-! # Symmetry, normalization, homogeneity and ellipticity of the elementary speed -/

noncomputable section

open Finset Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

variable {n k ℓ p : ℕ} {κ : Fin n → ℝ} {ε c : ℝ}

theorem sigma_symmetric (k : ℕ) (κ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    sigma k (κ ∘ σ) = sigma k κ := by
  let S := (Finset.univ : Finset (Fin n)).powersetCard k
  have he : S.map (Finset.mapEmbedding σ.toEmbedding).toEmbedding = S := by
    unfold S
    rw [← powersetCard_map]
    simp
  unfold sigma
  unfold S at he
  conv_rhs => rw [← he]
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun s _ ↦ (Finset.prod_map s σ.toEmbedding κ).symm

theorem sigma_homogeneous (k : ℕ) (κ : Fin n → ℝ) (t : ℝ) :
    sigma k (t • κ) = t^k * sigma k κ := by
  rw [sigma,sigma,Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, (Finset.mem_powersetCard.mp hs).2]

theorem sigma_one (n k : ℕ) : sigma k (fun _ : Fin n ↦ (1:ℝ)) = n.choose k := by
  simp [sigma,Finset.card_powersetCard]

theorem sigmaOmit_positive (hk : 1 ≤ k) (hkn : k ≤ n) (hκ : κ ∈ gammaPlus n)
    (i : Fin n) : 0 < sigmaOmit (k-1) κ i := by
  apply Finset.sum_pos
  · exact fun _ _ ↦ Finset.prod_pos fun i _ ↦ hκ i
  · rw [powersetCard_nonempty,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    omega

theorem normalizedSigma_positive (hkn : k ≤ n) (hκ : κ ∈ gammaPlus n) :
    0 < normalizedSigma k κ :=
  div_pos (sigma_pos hkn hκ) (by exact_mod_cast Nat.choose_pos hkn)

theorem normalizedRoot_smooth (hkn : k ≤ n) (hκ : κ ∈ gammaPlus n) :
    ContDiffAt ℝ ∞ (normalizedRoot k) κ := by
  have hh : ContDiffAt ℝ ∞ (normalizedSigma k) κ :=
    ((sigma_smooth n k).div_const _).contDiffAt
  exact contDiffAt_const.mul (hh.rpow_const_of_ne (normalizedSigma_positive hkn hκ).ne')

theorem normalizedRoot_partial (hk : 1 ≤ k) (hkn : k ≤ n) (hκ : κ ∈ gammaPlus n)
    (i : Fin n) :
    partialCurvature (normalizedRoot k) κ i =
      (n:ℝ) * (sigmaOmit (k-1) κ i / n.choose k * (k:ℝ)⁻¹ *
        normalizedSigma k κ ^ ((k:ℝ)⁻¹ - 1)) := by
  have hh := (sigma_deriv hk κ i).div_const (n.choose k:ℝ)
  have he := (hh.rpow_const (p:=(k:ℝ)⁻¹) (Or.inl (by
    rw [coordLine_zero]
    exact (normalizedSigma_positive hkn hκ).ne'))).const_mul (n:ℝ)
  rw [coordLine_zero] at he
  exact (partial_line ((normalizedRoot_smooth hkn hκ).differentiableAt (by simp)) i).unique he

theorem normalizedRoot_structure_i (hk : 1 ≤ k) (hkn : k ≤ n) :
    Assumption31i (normalizedRoot (n:=n) k) := by
  have hn : 0 < n := by omega
  have hc : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  refine ⟨fun _ hκ ↦ normalizedRoot_smooth hkn hκ,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos (normalizedSigma_positive hkn hx) _)
  · intro x hx i
    rw [normalizedRoot_partial hk hkn hx]
    have hv := normalizedSigma_positive hkn hx
    have hu := sigmaOmit_positive hk hkn hx i
    positivity
  · intro x hx t ht
    have he : normalizedSigma k (t • x) = t^k * normalizedSigma k x := by
      rw [normalizedSigma,sigma_homogeneous,mul_div_assoc,normalizedSigma]
    rw [normalizedRoot, normalizedRoot, he,
      Real.mul_rpow (pow_pos ht _).le (normalizedSigma_positive hkn hx).le,
      Real.pow_rpow_inv_natCast ht.le (by omega), mul_left_comm]
  · rw [normalizedRoot,normalizedSigma,sigma_one,div_self hc.ne',Real.one_rpow,mul_one]
  · intro x _ σ
    rw [normalizedRoot,normalizedRoot,normalizedSigma,normalizedSigma,sigma_symmetric]

end ParabolicCurvature
