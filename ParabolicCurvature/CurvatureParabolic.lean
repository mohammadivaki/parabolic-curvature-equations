import ParabolicCurvature.CurvatureWeight
import ParabolicCurvature.CurvatureReflection
import ParabolicCurvature.CurvatureCompact

/-! # Parabolicity of the support equation for both choices of speed -/

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature

namespace Analysis

variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {f : PrescribedData n}
    {G : Point n → ℝ} {Ω : Set (Point n)} {L : Law}
    {z : Point n} {r : Fin n → ℝ} {e : Fin n → Ambient n}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000

theorem SpectralRepresents.symbol (R : SpectralRepresents L F f G Ω)
    (h : Assumption31i F) (ho : IsOpen Ω) (hz : z ∈ Ω) (hg : DifferentiableAt ℝ G z)
    (he : Newton.Frame (unitNormal z) e) (hr : r ∈ gammaPlus n)
    (hd : compression z e = Matrix.diagonal r) {v : Ambient n} (hv : ⟪z.1.1,v⟫ = 0) :
    fderiv ℝ G z (increment v v) = ∑ i, ⟪e i,v⟫ ^ 2 * L.weight F r i := by
  have heq := increment_sum e (fun i ↦ ⟪e i,v⟫)
  rw [tangent_expand he hv] at heq
  rw [heq]
  simp only [map_sum,map_smul,smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [R.diagonal h ho hz hg he hr hd i,sq]
  · intro j _ hj
    rw [R.off_diagonal ho hz hg he hr hd hj.symm,mul_zero]
  · simp

theorem SpectralRepresents.parabolic (R : SpectralRepresents L F f G Ω)
    (hF : Assumption31i F) (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ G Ω) :
    Parabolic G Ω := by
  intro z hz v hv
  obtain ⟨r, hr, e, he, hd⟩ := R.principal z hz
  obtain ⟨j,hj⟩ := tangent_component he hv
  have hs := (hg.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  change 0 < fderiv ℝ G z (increment v.val v.val)
  rw [R.symbol hF ho hz hs he hr hd hv]
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (sq_nonneg _) (L.weight_pos hF hr i).le)
    ⟨j,Finset.mem_univ j,mul_pos (sq_pos_of_ne_zero hj) (L.weight_pos hF hr j)⟩

theorem Law.uniform_weight (L : Law) (h : Assumption31i F) {K : Set (Fin n → ℝ)}
    (hK : IsCompact K) (hΓ : K ⊆ gammaPlus n) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ r ∈ K, ∀ i, L.weight F r i ∈ Set.Icc a b := by
  cases L with
  | reciprocal => exact h.uniform_inverse_elliptic hK hΓ
  | direct =>
    refine compact_positive_weights hK (fun r hr ↦ Law.weight_pos .direct h (hΓ hr)) ?_
    intro r hr i
    have hc := h.inverse_smooth (hΓ hr)
    exact ((hc.continuousAt_fderiv (by simp)).clm_apply continuousAt_const).div
      (hc.continuousAt.pow 2) (pow_pos (h.inverse_positive (hΓ hr)) 2).ne'

theorem SpectralRepresents.uniform_parabolic (R : SpectralRepresents L F f G Ω)
    (hF : Assumption31i F) (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ G Ω)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hΓ : K ⊆ gammaPlus n) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ z ∈ Ω, ∀ e : Fin n → Ambient n, Newton.Frame (unitNormal z) e →
      ∀ r ∈ K, compression z e = Matrix.diagonal r →
      ∀ v : Ambient n, ⟪z.1.1,v⟫ = 0 →
        fderiv ℝ G z (increment v v) ∈ Set.Icc (a * ‖v‖^2) (b * ‖v‖^2) := by
  obtain ⟨a,b,ha,hb,hw⟩ := L.uniform_weight hF hK hΓ
  refine ⟨a,b,ha,hb,?_⟩
  intro z hz e he r hr hd v hv
  have hs := (hg.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  have heq : ‖v‖^2 = ∑ i, ⟪e i,v⟫ ^ 2 := by
    have hh := congrArg (fun w : Ambient n ↦ ⟪w,v⟫) (tangent_expand he hv)
    simpa only [sum_inner,real_inner_smul_left,← sq,real_inner_self_eq_norm_sq] using hh.symm
  rw [R.symbol hF ho hz hs he (hΓ hr) hd hv,heq,mul_comm a,mul_comm b,
    Finset.sum_mul,Finset.sum_mul]
  exact ⟨Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hw r hr i).1 (sq_nonneg _),
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hw r hr i).2 (sq_nonneg _)⟩

end Analysis

end ParabolicCurvature
