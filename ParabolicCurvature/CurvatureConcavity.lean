import ParabolicCurvature.CurvatureMatrix

/-! # Concavity of a spectral function of a positive definite matrix -/

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff Matrix.Norms.Operator

namespace ParabolicCurvature

namespace Evolution

variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {κ : Fin n → ℝ}

theorem spectral_doubly
    (hs : ∀ x ∈ gammaPlus n, ∀ σ : Equiv.Perm (Fin n), F (x ∘ σ) = F x)
    (hc : ConcaveOn ℝ (gammaPlus n) F) (hκ : κ ∈ gammaPlus n)
    {M : SqMat n} (hm : M ∈ doublyStochastic ℝ (Fin n)) : F κ ≤ F (M *ᵥ κ) := by
  obtain ⟨w, hw, hws, he⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hm
  let p : Equiv.Perm (Fin n) → Fin n → ℝ := fun σ ↦ κ ∘ σ
  have hp (σ : Equiv.Perm (Fin n)) : p σ ∈ gammaPlus n := fun _ ↦ hκ _
  have hev (σ : Equiv.Perm (Fin n)) : F (p σ) = F κ := hs _ hκ σ
  have ht := hc.le_map_sum (fun i _ ↦ hw i) hws (fun σ _ ↦ hp σ)
  simp only [hev,← Finset.sum_smul,hws,one_smul] at ht
  rw [← he,Matrix.sum_mulVec]
  simpa only [smul_mulVec,permMatrix_mulVec,p] using ht

theorem conjugate_spectral (U : unitary (SqMat n)) {M : SqMat n} (hm : M.IsHermitian) :
    star U.val * M * U.val = (star U * hm.eigenvectorUnitary).val *
      diagonal hm.eigenvalues * star (star U * hm.eigenvectorUnitary).val := by
  conv_lhs => rw [real_spectral hm]
  change _ = (star U.val * hm.eigenvectorUnitary.val) * _ *
    star (star U.val * hm.eigenvectorUnitary.val)
  simp only [star_mul,star_star,mul_assoc]

theorem spectral_le {G : Mat n → ℝ} (hg : IsSpectral G F)
    (hs : ∀ x ∈ gammaPlus n, ∀ σ : Equiv.Perm (Fin n), F (x ∘ σ) = F x)
    (hc : ConcaveOn ℝ (gammaPlus n) F) (U : unitary (SqMat n))
    {M : SqMat n} (hm : M.PosDef) :
    G (entries M) ≤ F (fun i ↦ (star U.val * M * U.val) i i) := by
  have hx : hm.isHermitian.eigenvalues ∈ gammaPlus n := hm.eigenvalues_pos
  conv_lhs => rw [real_spectral hm.isHermitian,hg _ hx]
  rw [conjugate_spectral U hm.isHermitian,orthogonal_diagonal]
  exact spectral_doubly hs hc hx (unitary_square_doubly _)

theorem posDef_convex (n : ℕ) : Convex ℝ {A : SqMat n | A.PosDef} := by
  intro X hx Y hy a b ha hb hab
  change X.PosDef at hx
  change Y.PosDef at hy
  rcases ha.eq_or_lt with he|he
  · exact PosDef.posSemidef_add (hx.posSemidef.smul ha) (hy.smul (by linarith : 0 < b))
  exact (hx.smul he).add_posSemidef (hy.posSemidef.smul hb)

theorem spectral_concave {G : Mat n → ℝ} (hg : IsSpectral G F)
    (hs : ∀ x ∈ gammaPlus n, ∀ σ : Equiv.Perm (Fin n), F (x ∘ σ) = F x)
    (hc : ConcaveOn ℝ (gammaPlus n) F) :
    ConcaveOn ℝ {A : SqMat n | A.PosDef} (fun M ↦ G (entries M)) := by
  refine ⟨posDef_convex n,?_⟩
  intro X hx Y hy a b ha hb hab
  have hm : (a • X + b • Y).PosDef := posDef_convex n hx hy ha hb hab
  let U := hm.isHermitian.eigenvectorUnitary
  let d (W : SqMat n) := fun i ↦ (star U.val * W * U.val) i i
  have hd {W : SqMat n} (hw : W.PosDef) : d W ∈ gammaPlus n := by
    have hu : IsUnit U.val := ⟨⟨U.val,star U.val,U.property.2,U.property.1⟩,rfl⟩
    exact fun _ ↦ (hw.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hu)).diag_pos
  have he : a • d X + b • d Y = hm.isHermitian.eigenvalues := by
    have hi : d (a • X + b • Y) = hm.isHermitian.eigenvalues := by
      unfold d
      conv_lhs =>
        enter [i]
        rw [real_spectral hm.isHermitian]
      have hu := U.property.1
      ext i
      change (star U.val * (U.val * diagonal hm.isHermitian.eigenvalues * star U.val) * U.val) i i = _
      rw [← mul_assoc,← mul_assoc,hu,one_mul,mul_assoc,hu,mul_one,Matrix.diagonal_apply_eq]
    rw [← hi]
    ext i
    simp [d,mul_add,add_mul]
  have hv := hc.2 (hd hx) (hd hy) ha hb hab
  rw [he] at hv
  refine (add_le_add (smul_le_smul_of_nonneg_left (spectral_le hg hs hc U hx) ha)
    (smul_le_smul_of_nonneg_left (spectral_le hg hs hc U hy) hb)).trans (hv.trans ?_)
  conv_rhs => rw [real_spectral hm.isHermitian]; dsimp only; rw [hg _ hm.eigenvalues_pos]

theorem inverse_spectral_concave {G : Mat n → ℝ} (hg : IsSpectral G F)
    (h : Assumption31i F) (hc : ConcaveOn ℝ (gammaPlus n) (inverseCurvature F)) :
    ConcaveOn ℝ {A : SqMat n | A.PosDef} (fun M ↦ (G (entries M⁻¹))⁻¹) := by
  let H : Mat n → ℝ := fun X ↦ (G (entries (Matrix.of X)⁻¹))⁻¹
  have hs : IsSpectral H (inverseCurvature F) := by
    intro x hx U
    change (G (entries (U.val * diagonal x * star U.val)⁻¹))⁻¹ = _
    rw [inverse_of_conjugate _ hx,hg _ (gammaPlus_inv hx)]
    rfl
  exact spectral_concave hs (fun _ hx σ ↦ congrArg (·⁻¹)
    (h.symmetric _ (gammaPlus_inv hx) σ)) hc

end Evolution

end ParabolicCurvature
