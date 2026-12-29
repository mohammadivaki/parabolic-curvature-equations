import ParabolicCurvature.PolarEigen

/-! # Smoothness and ellipticity on positive shape operators -/

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ChristoffelMinkowski.Short (Endomorphism)
open InnerProductSpace

namespace ParabolicCurvature.Analysis.Polar
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1000000

variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {z : Point n}


def normalizedDual (F : (Fin n → ℝ) → ℝ) (r : Fin n → ℝ) :=
  (n:ℝ)^2 * inverseCurvature F r

theorem dual_structure (h : Assumption31i F) : Assumption31i (normalizedDual F) := by
  have hn := h.dimension_pos
  refine ⟨fun _ hx => contDiffAt_const.mul (h.inverse_smooth hx),
    fun _ hx => mul_pos (pow_pos hn _) (h.inverse_positive hx),?_,?_,?_,?_⟩
  · intro r hr i
    have hs := (h.inverse_smooth hr).differentiableAt (by simp)
    exact ((partial_line ((contDiffAt_const.mul (h.inverse_smooth hr) :
      ContDiffAt ℝ ∞ (normalizedDual F) r).differentiableAt (by simp)) i).unique
      ((partial_line hs i).const_mul ((n:ℝ)^2))).symm ▸
        mul_pos (pow_pos hn _) (h.inverse_elliptic hr i)
  · intro r hr t ht
    rw [normalizedDual,h.inverse_homogeneous hr ht,normalizedDual]
    ring
  · simp only [normalizedDual,inverseCurvature,inv_one,h.normalized]
    field_simp
  · intro r hr σ
    unfold normalizedDual inverseCurvature
    rw [show (fun i => ((r ∘ σ) i)⁻¹) = (fun i => (r i)⁻¹) ∘ σ from rfl,
      h.symmetric _ (gammaPlus_inv hr)]

def evalShape (F : (Fin n → ℝ) → ℝ) (z : Point n) := F (eigen z)

theorem shape_value {G : Point n → ℝ} (h : Assumption31i F)
    (H : SpectralRepresents .reciprocal (normalizedDual F) (fun _ => 1) G (rootDomain n))
    (hz : z ∈ rootDomain n) :
    evalShape F z = (n:ℝ)^2 * (G z + 1) := by
  obtain ⟨hr,_,e,he,hd⟩ := eigen_frame hz
  have hn := h.dimension_pos
  rw [H.value z hz e he _ hr 1 (by simpa using hd)]
  simp only [Law.speed,normalizedDual,inverseCurvature,inv_inv,inv_one,sub_add_cancel,evalShape,
    mul_inv_rev]
  field_simp

theorem evalShape_regular (h : Assumption31i F) (hz : z ∈ rootDomain n) :
    ContDiffAt ℝ ∞ (evalShape F) z ∧
      ∀ v : Ambient n, v ≠ 0 → ⟪z.1.1,v⟫ = 0 →
        0 < fderiv ℝ (evalShape F) z (increment v v) := by
  have hD := dual_structure h
  obtain ⟨g,hg⟩ := hD.spectral
  let G := SpectralLift.speed g .reciprocal (fun _ => 1)
  have he : ExtendedSpeed .reciprocal (normalizedDual F) (fun _ => 1) G (rootDomain n) :=
    hg.extended hD _ (fun _ _ _ _ _ _ => one_pos) (fun _ _ _ _ _ _ => contDiffAt_const)
  have hs := he.smooth.contDiffAt (he.domain.mem_nhds hz)
  have hd : evalShape F =ᶠ[𝓝 z] fun y => (n:ℝ)^2 * (G y + 1) := by
    filter_upwards [he.domain.mem_nhds hz] with y hy using shape_value h he.spectral hy
  refine ⟨(contDiffAt_const.mul (hs.add contDiffAt_const)).congr_of_eventuallyEq hd,?_⟩
  intro v hv ht
  have H := hs.differentiableAt (by simp)
  have h' := (H.hasFDerivAt.add_const (1:ℝ)).const_smul ((n:ℝ)^2)
  rw [(h'.congr_of_eventuallyEq hd).fderiv,smul_apply,smul_eq_mul]
  apply mul_pos (pow_pos h.dimension_pos _)
  obtain ⟨r, hr, e, hf, hp⟩ := root_principal hz
  rw [he.spectral.symbol hD he.domain hz H hf hr hp ht]
  have hi : ∃ i, ⟪e i,v⟫ ≠ 0 := by
    by_contra! hzero
    have hh := tangent_expand hf ht
    simp [hzero,hv.symm] at hh
  obtain ⟨i,hi⟩ := hi
  exact Finset.sum_pos' (fun j _ => mul_nonneg (sq_nonneg _)
      (Law.weight_pos .reciprocal hD hr j).le)
    ⟨i,Finset.mem_univ _,mul_pos (sq_pos_of_ne_zero hi) (Law.weight_pos .reciprocal hD hr i)⟩

end ParabolicCurvature.Analysis.Polar
