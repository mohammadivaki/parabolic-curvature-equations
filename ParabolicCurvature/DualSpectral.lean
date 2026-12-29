import ParabolicCurvature.PolarConcavity

/-! # The inverse curvature function on the dual graph -/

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

open Matrix ParabolicCurvature.Evolution

theorem inverse_regular (h : Assumption31i F) (hz : z ∈ rootDomain n) :
    ContDiffAt ℝ ∞ (evalShape (inverseCurvature F)) z ∧
      ∀ v : Ambient n, v ≠ 0 → ⟪z.1.1,v⟫ = 0 →
        0 < fderiv ℝ (evalShape (inverseCurvature F)) z (increment v v) := by
  have hD := h
  obtain ⟨g,hg⟩ := hD.spectral
  let G := SpectralLift.speed g .reciprocal (fun _ => 1)
  have he : ExtendedSpeed .reciprocal F (fun _ => 1) G (rootDomain n) :=
    hg.extended hD _ (fun _ _ _ _ _ _ => one_pos) (fun _ _ _ _ _ _ => contDiffAt_const)
  have hs := he.smooth.contDiffAt (he.domain.mem_nhds hz)
  have hd : evalShape (inverseCurvature F) =ᶠ[𝓝 z] fun y => G y + 1 := by
    filter_upwards [he.domain.mem_nhds hz] with y hy
    obtain ⟨hr,_,e,hf,hp⟩ := eigen_frame hy
    rw [he.spectral.value y hy e hf _ hr 1 (by simpa using hp)]
    simp [evalShape,Law.speed,inverseCurvature]
  refine ⟨(hs.add contDiffAt_const).congr_of_eventuallyEq hd,?_⟩
  intro v hv ht
  have H := hs.differentiableAt (by simp)
  have h' := H.hasFDerivAt.add_const (1:ℝ)
  rw [(h'.congr_of_eventuallyEq hd).fderiv]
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


theorem dual_symmetric (h : Assumption31i F) (p : Fin n → ℝ) (hp : p ∈ gammaPlus n)
    (σ : Equiv.Perm (Fin n)) :
    inverseCurvature F (p ∘ σ) = inverseCurvature F p := by
  unfold inverseCurvature
  rw [show (fun i => ((p ∘ σ) i)⁻¹) = (fun i => (p i)⁻¹) ∘ σ from rfl,
    h.symmetric _ (gammaPlus_inv hp)]

theorem inverse_diagonal_bound (hF : Assumption31i F)
    (hc : ConcaveOn ℝ (gammaPlus n) (inverseCurvature F))
    {A : SqMat n} {κ : Fin n → ℝ} (hκ : κ ∈ gammaPlus n)
    (U V : unitary (SqMat n)) (he : A = V.val * diagonal κ * star V.val) :
    let d := fun i => (star U.val * A * U.val) i i
    d ∈ gammaPlus n ∧ inverseCurvature F κ ≤ inverseCurvature F d := by
  let W := star U * V
  have hh : star U.val * A * U.val = W.val * diagonal κ * star W.val := by
    rw [he]
    change _ = (star U.val * V.val) * diagonal κ * star (star U.val * V.val)
    simp only [star_mul,star_star,mul_assoc]
  dsimp only
  rw [hh,orthogonal_diagonal]
  have hw := unitary_square_doubly W
  refine ⟨?_,spectral_doubly (dual_symmetric hF) hc hκ hw⟩
  intro i
  have hpos : ∃ j, 0 < W.val i j ^ 2 := by
    by_contra! h
    have hz : (∑ j, W.val i j ^ 2) ≤ 0 := Finset.sum_nonpos fun j _ => h j
    have heq : ∑ j, W.val i j ^ 2 = 1 := sum_row_of_mem_doublyStochastic hw i
    linarith
  obtain ⟨j,hj⟩ := hpos
  exact Finset.sum_pos' (fun k _ => mul_nonneg (sq_nonneg _) (hκ k).le)
    ⟨j,Finset.mem_univ _,mul_pos hj (hκ _)⟩


theorem dual_curvature_value (h : Assumption31i F) (hz : z ∈ rootDomain n)
    {κ : Fin n → ℝ} (hκ : κ ∈ gammaPlus n) {e : Fin n → Ambient n}
    (hf : Newton.Frame (unitNormal z) e) (hp : compression z e = diagonal (fun i => (κ i)⁻¹)) :
    evalShape (inverseCurvature F) z = (F κ)⁻¹ := by
  obtain ⟨g,hg⟩ := h.spectral
  have H := hg.spectral .reciprocal (fun _ => 1)
  obtain ⟨hr,_,p,he,hd⟩ := eigen_frame hz
  have heq := (H.value z hz p he _ hr 1 (by simpa using hd)).symm.trans
    (H.value z hz e hf _ (gammaPlus_inv hκ) 1 (by simpa using hp))
  simpa [evalShape,Law.speed,inverseCurvature] using heq

end ParabolicCurvature.Analysis.Polar
