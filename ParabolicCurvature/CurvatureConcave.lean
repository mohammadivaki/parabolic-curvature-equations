import ParabolicCurvature.CurvatureConcavity

/-! # The matrix second derivative in the concave case -/

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff Matrix.Norms.Operator

namespace ParabolicCurvature

namespace Evolution

variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {κ : Fin n → ℝ}

namespace Curvature

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {c : Chart n U V}

theorem second_nonpos (f : Curvature c) (hf : c.Frame) (hg : IsSpectral f.F F)
    (h : Assumption31i F) (hc : ConcaveOn ℝ (gammaPlus n) F)
    (hκ : c.κ ∈ gammaPlus n) (η : Mat n) (hη : ∀ i j, η i j = η j i) :
    fderiv ℝ (fderiv ℝ f.F) (field c.A c.z) η η ≤ 0 := by
  let Z := Matrix.of η
  have hz : Z.IsHermitian := by
    ext i j
    simp [Z,hη j i]
  let L : ℝ → Mat n := fun t ↦ field c.A c.z + t • η
  have hL (t : ℝ) : HasDerivAt L η t := by
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const η).const_add (field c.A c.z)
  have he : L 0 = field c.A c.z := by simp [L]
  have hs : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (f.F ∘ L) (D η f.F (L t)) t := by
    have ht : Tendsto L (𝓝 0) (𝓝 (field c.A c.z)) := he ▸ (hL 0).continuousAt.tendsto
    filter_upwards [ht.eventually (nearby f.smooth)] with t ht
    exact ht.hasFDerivAt.comp_hasDerivAt _ (hL t)
  have hd := (diff (regD f.smooth η)).hasFDerivAt.comp_hasDerivAt_of_eq _ (hL 0) he.symm
  have hm : ∀ᶠ t : ℝ in 𝓝 0, (f.F ∘ L) t + (f.F ∘ L) (-t) ≤ 2 * (f.F ∘ L) 0 := by
    have hv := positive_diagonal_line hκ hz
    have ht : Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) := by simpa using
      (continuous_neg.continuousAt (x:=(0:ℝ))).tendsto
    filter_upwards [hv,ht.eventually hv] with t h₁ h₂
    have hh := (spectral_concave hg h.symmetric hc).2 h₁ h₂
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    have hu : (1/2:ℝ) • (Matrix.diagonal c.κ + t • Z) +
        (1/2:ℝ) • (Matrix.diagonal c.κ + (-t) • Z) = Matrix.diagonal c.κ := by
      rw [← smul_add,neg_smul,add_add_add_comm,add_neg_cancel,add_zero,← two_smul ℝ,
        smul_smul]
      norm_num
    rw [hu,smul_eq_mul,smul_eq_mul] at hh
    simp only [Function.comp_apply,L,frame_entries hf,zero_smul,add_zero]
    change f.F (entries (Matrix.diagonal c.κ + t • Z)) +
      f.F (entries (Matrix.diagonal c.κ + (-t) • Z)) ≤ _
    linarith
  have hh : D η (D η f.F) (field c.A c.z) ≤ 0 := midpoint_second hm hs hd
  rw [DD (f.smooth.of_le (by simp))] at hh
  exact hh

end Curvature

end Evolution

end ParabolicCurvature
