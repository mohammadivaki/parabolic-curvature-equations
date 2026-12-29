import ParabolicCurvature.CurvatureTrace
import ParabolicCurvature.StructureInverse
import ParabolicCurvature.StructureBoundary

/-! # Convex speeds and the remark following Assumption 3.1 -/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {κ : Fin n → ℝ} {c C : ℝ}

/-- Part (iii) for spherical space. -/
structure Assumption31iii (F : (Fin n → ℝ) → ℝ) : Prop extends Assumption31ii F where
  concave : ConcaveOn ℝ (gammaPlus n) F

/-- Part (iv) for de Sitter space. Uniform monotonicity means a common
positive lower bound for all the eigenvalue derivatives up to the boundary. -/
structure Assumption31iv (F : (Fin n → ℝ) → ℝ) : Prop where
  convex : ConvexOn ℝ (gammaPlus n) F
  uniform : ∃ c : ℝ, 0 < c ∧ ∀ κ ∈ gammaPlus n, ∀ i, c ≤ partialCurvature F κ i

theorem Assumption31iv.trace_pos (h : Assumption31iv F) (hi : Assumption31i F) :
    ∃ c : ℝ, 0 < c ∧ ∀ κ ∈ gammaPlus n, c ≤ ∑ i, partialCurvature F κ i := by
  obtain ⟨a,ha,hu⟩ := h.uniform
  refine ⟨(n:ℝ)*a,mul_pos hi.dimension_pos ha,fun κ hκ ↦ ?_⟩
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ hu κ hκ i)

theorem Assumption31i.inverse_concave_of_convex (h : Assumption31i F)
    (hf : ConvexOn ℝ (gammaPlus n) F) :
    ConcaveOn ℝ (gammaPlus n) (inverseCurvature F) := by
  apply h.inverse_concave_of_level
  intro x hx y hy hx' hy' a b ha hb hab
  have he : (fun i ↦ ((a • x + b • y) i)⁻¹) ≤
      a • (fun i ↦ (x i)⁻¹) + b • (fun i ↦ (y i)⁻¹) := by
    intro i
    simpa using inverse_monomial_convex {i} hx hy ha hb hab
  have hp := gammaPlus_inv (gammaPlus_convex n hx hy ha hb hab)
  have hq := gammaPlus_convex n (gammaPlus_inv hx) (gammaPlus_inv hy) ha hb hab
  have hv := (h.strictMonoOn.monotoneOn hp hq he).trans
    (hf.2 (gammaPlus_inv hx) (gammaPlus_inv hy) ha hb hab)
  simp only [inverseCurvature,inv_eq_one] at hx' hy'
  rw [hx',hy',smul_eq_mul,smul_eq_mul,mul_one,mul_one,hab] at hv
  simpa [inverseCurvature] using (inv_le_inv₀ one_pos (h.positive _ hp)).mpr hv

theorem Assumption31i.inverse_boundary_of_convex (h : Assumption31i F)
    (hf : ConvexOn ℝ (gammaPlus n) F) {x : Fin n → ℝ} (hx : x ∈ frontier (gammaPlus n)) :
    Tendsto (inverseCurvature F) (𝓝[gammaPlus n] x) (𝓝 0) := by
  obtain ⟨i,hi⟩ := gammaPlus_boundary_zero hx
  have ht := (continuous_apply i).continuousWithinAt (x:=x) (s:=gammaPlus n) |>.tendsto
  rw [hi] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact (h.inverse_positive hy).le
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hp := gammaPlus_inv hy
  have hh := h.upper_curvature_convex hf hp le_rfl i
  simpa only [inverseCurvature,inv_inv] using (inv_le_inv₀ (h.positive _ hp) (hp i)).mpr hh

theorem Assumption31iv.inverse_properties (h : Assumption31iv F) (hi : Assumption31i F) :
    Assumption31ii F :=
  ⟨hi.inverse_concave_of_convex h.convex, fun _ hx ↦ hi.inverse_boundary_of_convex h.convex hx⟩

end ParabolicCurvature
