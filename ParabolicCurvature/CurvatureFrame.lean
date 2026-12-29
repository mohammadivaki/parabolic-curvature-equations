import ParabolicCurvature.CurvatureMatrix
import ParabolicCurvature.CurvatureTrace

/-! # The eigenvalue derivatives in the principal frame -/

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff Matrix.Norms.Operator

namespace ParabolicCurvature

namespace Evolution

variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {κ : Fin n → ℝ}

namespace Curvature

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {c : Chart n U V}

private theorem diagonal_affine (κ v : Fin n → ℝ) (t : ℝ) :
    entries (Matrix.diagonal (κ + t • v)) =
      entries (Matrix.diagonal κ) + t • entries (Matrix.diagonal v) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [entries]
  simp [entries,hij]

theorem spectral_weight (f : Curvature c) (hf : c.Frame) (hg : IsSpectral f.F F)
    (h : Assumption31i F) (hκ : c.κ ∈ gammaPlus n) (i : Fin n) :
    f.w i = partialCurvature F c.κ i := by
  let v : Fin n → ℝ := Pi.single i (1:ℝ)
  let Y := entries (Matrix.diagonal v)
  let L : ℝ → Mat n := fun t ↦ field c.A c.z + t • Y
  have hd : HasDerivAt L Y 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const Y).const_add (field c.A c.z)
  have he := (diff f.smooth).hasFDerivAt.comp_hasDerivAt_of_eq _ hd (by simp [L])
  have ht : Tendsto (coordLine c.κ i) (𝓝 0) (𝓝 c.κ) := by
    have hc : Continuous (coordLine c.κ i) := by unfold coordLine; fun_prop
    simpa using hc.tendsto 0
  have hh : (fun t ↦ F (coordLine c.κ i t)) =ᶠ[𝓝 0] f.F ∘ L := by
    filter_upwards [ht.eventually ((gammaPlus_open n).eventually_mem hκ)] with t h₁
    rw [← hg.diagonal_eq h₁]
    unfold coordLine
    rw [diagonal_affine,Function.comp_apply]
    unfold L
    rw [frame_entries hf]
  have hw : D Y f.F (field c.A c.z) = partialCurvature F c.κ i :=
    (he.congr_of_eventuallyEq hh).unique (partial_line (diff (h.smooth _ hκ)) i)
  rw [f.diagonal] at hw
  simpa [Y,v,entries,Pi.single_apply] using hw

theorem weight_pos (f : Curvature c) (hf : c.Frame) (hg : IsSpectral f.F F)
    (h : Assumption31i F) (hκ : c.κ ∈ gammaPlus n) (i : Fin n) : 0 < f.w i :=
  (f.spectral_weight hf hg h hκ i).symm ▸ h.elliptic _ hκ i

theorem trace_ge (f : Curvature c) (hf : c.Frame) (hg : IsSpectral f.F F)
    (h : Assumption31i F) (hc : ConcaveOn ℝ (gammaPlus n) F) (hκ : c.κ ∈ gammaPlus n) :
    (n:ℝ) ≤ f.tr := by
  simp only [tr,f.spectral_weight hf hg h hκ]
  exact h.trace_ge hc hκ

theorem square_le (f : Curvature c) (hf : c.Frame) (hg : IsSpectral f.F F)
    (h : Assumption31i F) (hc : ConvexOn ℝ (gammaPlus n) F) (hκ : c.κ ∈ gammaPlus n) :
    f.square ≤ f.value c.z ^ 2 := by
  simp only [square,f.spectral_weight hf hg h hκ,f.spectral_value hf hg hκ]
  exact h.square_le hc hκ

end Curvature

end Evolution

end ParabolicCurvature
