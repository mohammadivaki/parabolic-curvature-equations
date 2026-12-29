import ParabolicCurvature.CurvatureVariation

/-! # The eigenvalue derivatives of the two support speeds -/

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

def Law.weight (L : Law) (F : (Fin n → ℝ) → ℝ) (r : Fin n → ℝ) (i : Fin n) : ℝ :=
  match L with
  | .reciprocal => partialCurvature (inverseCurvature F) r i
  | .direct => partialCurvature (inverseCurvature F) r i / inverseCurvature F r ^ 2

theorem Law.weight_pos (L : Law) (h : Assumption31i F) (hr : r ∈ gammaPlus n) (i : Fin n) :
    0 < L.weight F r i := by
  cases L with
  | reciprocal => exact h.inverse_elliptic hr i
  | direct =>
    exact div_pos (h.inverse_elliptic hr i) (pow_pos (h.inverse_positive hr) _)

theorem Law.weight_deriv (L : Law) (h : Assumption31i F) (hr : r ∈ gammaPlus n) (i : Fin n)
    (b : ℝ) : HasDerivAt (fun t ↦ L.speed (F (fun j ↦ (coordLine r i t j)⁻¹)) b)
      (L.weight F r i) 0 := by
  have hd := partial_line ((h.inverse_smooth hr).differentiableAt (by simp)) i
  cases L with
  | reciprocal => exact hd.sub_const b⁻¹
  | direct =>
    have hv := (hd.fun_inv (by simpa using (h.inverse_positive hr).ne')).const_sub b
    simpa [inverseCurvature,weight,speed] using! hv

theorem SpectralRepresents.diagonal (R : SpectralRepresents L F f G Ω)
    (h : Assumption31i F) (ho : IsOpen Ω) (hz : z ∈ Ω) (hg : DifferentiableAt ℝ G z)
    (he : Newton.Frame (unitNormal z) e) (hr : r ∈ gammaPlus n) (hd : compression z e = diagonal r)
    (i : Fin n) : fderiv ℝ G z (increment (e i) (e i)) = L.weight F r i := by
  let Y := increment (e i) (e i)
  apply (derivative_increment hg Y).unique
  have ht : Tendsto (coordLine r i) (𝓝 0) (𝓝 r) := by
    have hc : Continuous (coordLine r i) := by unfold coordLine; fun_prop
    simpa using hc.tendsto 0
  apply (L.weight_deriv h hr i (f (z.1.2.1,position z,z.1.1))).congr_of_eventuallyEq
  filter_upwards [(tendsto_increment z Y).eventually (ho.eventually_mem hz),
    ht.eventually ((gammaPlus_open n).eventually_mem hr)] with t ht ht'
  have hfr : Newton.Frame (unitNormal (z + t • Y)) e := by
    rw [increment_normal]
    exact he
  have hh := R.value _ ht _ hfr _ ht' 1 (by
    rw [compression_increment he,hd,axisSym_update]
    simp)
  rw [increment_prescribed] at hh
  exact hh

end Analysis

end ParabolicCurvature
