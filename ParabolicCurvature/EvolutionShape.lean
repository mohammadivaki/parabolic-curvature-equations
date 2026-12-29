import ParabolicCurvature.EvolutionHessian
import ParabolicCurvature.EvolutionSpeed

/-! # Evolution of the Weingarten operator -/
noncomputable section
open Filter Topology
open scoped ContDiff

namespace ParabolicCurvature.Evolution

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {c : Chart n U V} {r : c.Radial}
open Chart

/-- The first four terms of the reaction in (4.3), for the i-th eigenvalue. -/
def reaction (d : Datum r) (f : Curvature c) (i : Fin n) :=
  c.σ * f.prime * f.square * c.κ i -
  c.σ * (f.prime * f.value c.z + velocity d f c.z) * c.κ i^2 +
  c.K * (-velocity d f c.z + f.prime * f.value c.z) - c.K * f.prime * f.tr * c.κ i

theorem Curvature.contract (f : Curvature c) (h : c.Frame) (i j : Fin n) :
    ∑ k, f.w k * D (c.e j) (D (c.e i) (c.A k k)) c.z =
      (∑ k, f.w k * c.covDD c.A c.κ i j k) +
      δ i j * (c.σ * c.κ i * f.square -
        (c.σ * c.κ i^2 - c.K) * f.value c.z - c.K * c.κ i * f.tr) := by
  rw [← f.trace_eq h,Curvature.square,Curvature.tr]
  simp only [Finset.mul_sum,mul_sub]
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [h.commutation]
  ring

/-- Equation (4.3). -/
theorem shape_equation (d : Datum r) (f : Curvature c) (h : c.Motion (velocity d f))
    (i j : Fin n) :
    f.tensorL c.A c.κ i j =
      δ i j * reaction d f i + f.quadratic i j - D (c.e j) (D (c.e i) d.value) c.z := by
  have he : D (c.e j) (D (c.e i) (velocity d f)) c.z =
      D (c.e j) (D (c.e i) d.value) c.z - D (c.e j) (D (c.e i) f.speed) c.z :=
    DD_sub _ _ (d.reg h.toFrame) (f.speed_reg h.toFrame)
  rw [Curvature.tensorL,h.shape_time,he,f.speed_DD h.toFrame,f.contract h.toFrame,reaction]
  ring

/-- Lemma 4.2 in arbitrary principal components i and j. The nine second
derivative terms of the prescribed function are expanded in Datum.hess_blocks. -/
theorem lemma_4_2 (d : Datum r) (f : Curvature c) (h : c.Motion (velocity d f))
    (i j : Fin n) :
    f.tensorL c.A c.κ i j =
      δ i j * (reaction d f i - d.lower i) + f.quadratic i j - d.hess i j -
      ∑ l, D (c.e l) (c.A i j) c.z * d.drift l := by
  rw [shape_equation d f h,d.hessian h.toFrame]
  ring

end ParabolicCurvature.Evolution
