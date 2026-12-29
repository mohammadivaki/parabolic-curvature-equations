import ParabolicCurvature.CurvatureParabolic
import ParabolicCurvature.CurvatureBounds

/-! # Positive tangent matrices and the parabolic constants after Lemma 5.2 -/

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

theorem SpectralRepresents.positive_compression (R : SpectralRepresents L F f G Ω)
    (hz : z ∈ Ω) (he : Newton.Frame (unitNormal z) e) : (compression z e).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp [compression,add_comm]
  intro a ha
  let v := ∑ i, a i • e i
  have hn : v ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
    intro hv
    have hh := congrArg (fun w : Ambient n ↦ ⟪e i,w⟫) hv
    apply hi
    simpa [v,inner_sum,real_inner_smul_right,he.orth] using hh
  have hp := norm_pos_iff.mpr hn
  let u : Directions n := ⟨‖v‖⁻¹ • v, by simp [norm_smul,hp.ne']⟩
  have ht : ⟪z.1.1,u.val⟫ = 0 := by
    have hh : ⟪unitNormal z,v⟫ = 0 := by
      simp [v,inner_sum,real_inner_smul_right,he.normal]
    rw [unitNormal,real_inner_smul_left] at hh
    have hv := (mul_eq_zero.mp hh).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (R.normal z hz)))
    exact (real_inner_smul_right _ _ _).trans (by rw [hv,mul_zero])
  have hs := (R.strict hz).2 u ht
  change 0 < ⟪‖v‖⁻¹ • v,z.1.2.2 (‖v‖⁻¹ • v)⟫ at hs
  rw [map_smul,real_inner_smul_right,real_inner_smul_left] at hs
  have hw := pos_of_mul_pos_right (pos_of_mul_pos_right hs (inv_pos.mpr hp).le) (inv_pos.mpr hp).le
  unfold v at hw
  rw [compression_quadratic] at hw
  convert hw using 1
  simp only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Uniform parabolicity on the part of the jet domain for which the
curvatures are bounded below and the speed F is bounded above. -/
theorem SpectralRepresents.uniform_from_curvature (R : SpectralRepresents L F f G Ω)
    (hF : Assumption31i F) (hB : Assumption31ii F) (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ G Ω)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ z ∈ Ω, ∀ e : Fin n → Ambient n, Newton.Frame (unitNormal z) e →
      ∀ r ∈ gammaPlus n, compression z e = Matrix.diagonal r →
      (∀ i, c ≤ (r i)⁻¹) → F (fun i ↦ (r i)⁻¹) ≤ C →
      ∀ v : Ambient n, ⟪z.1.1,v⟫ = 0 →
        fderiv ℝ G z (increment v v) ∈ Set.Icc (a * ‖v‖^2) (b * ‖v‖^2) := by
  obtain ⟨K,hK,hΓ,hk⟩ := hB.compact_inverse_superlevel (r:=c⁻¹) (inv_pos.mpr hC)
  obtain ⟨a,b,ha,hb,hw⟩ := R.uniform_parabolic hF ho hg hK hΓ
  refine ⟨a,b,ha,hb,?_⟩
  intro z hz e he r hr hd hl hu
  refine hw z hz e he r (hk r hr ?_ ?_) hd
  · intro i
    simpa using (inv_le_inv₀ (inv_pos.mpr (hr i)) hc).mpr (hl i)
  exact (inv_le_inv₀ hC (hF.positive _ (gammaPlus_inv hr))).mpr hu

end Analysis

end ParabolicCurvature
