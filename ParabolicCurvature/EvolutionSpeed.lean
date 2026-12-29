import ParabolicCurvature.EvolutionData

/-! # Evolution of the normal speed and the linear radial function -/
noncomputable section
open Filter Topology
open scoped ContDiff

namespace ParabolicCurvature.Evolution

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {c : Chart n U V} {r : c.Radial} {u : U → ℝ}
open Chart

def velocity (d : Datum r) (f : Curvature c) := fun y => d.value y - f.speed y

theorem Curvature.trace_time (f : Curvature c) (h : c.Motion u) :
    D c.t f.speed c.z =
      -f.prime * (∑ i, f.w i * D (c.e i) (D (c.e i) u) c.z) -
      (c.σ * f.prime * f.square + c.K * f.prime * f.tr) * u c.z := by
  rw [f.speed_D h.toFrame]
  have he : ∑ i, f.w i * D c.t (c.A i i) c.z =
      -(∑ i, f.w i * D (c.e i) (D (c.e i) u) c.z) -
      (c.σ * f.square + c.K * f.tr) * u c.z := by
    unfold Curvature.square Curvature.tr
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_mul,
      ← Finset.sum_neg_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [h.shape_time]
    simp only [δ,ite_true]
    ring
  rw [he]
  ring

/-- Lemma 4.1 in an orthonormal principal frame. The two drift terms are
contracted against ϑ∇r and the derivative of φ in the normal variable. -/
theorem lemma_4_1 (d : Datum r) (f : Curvature c) (h : c.Motion (velocity d f)) :
    f.L (velocity d f) =
      (c.σ * f.prime * f.square + c.K * f.prime * f.tr + d.orderZero) * velocity d f c.z -
      ∑ i, D (c.e i) (velocity d f) c.z * d.drift i := by
  have he : D c.t (velocity d f) c.z = D c.t d.value c.z - D c.t f.speed c.z :=
    D_sub _ (diff (d.reg h.toFrame)) (diff (f.speed_reg h.toFrame))
  rw [Curvature.L,he,d.time h,f.trace_time h]
  ring

namespace Chart.Radial
variable (r : c.Radial)

theorem theta_time (h : c.Motion u) :
    D c.t r.theta c.z = c.K * u c.z * c.B (c.N c.z) r.pole := by
  unfold theta
  by_cases hk : c.K = 0
  · simp [hk]
  simp only [ite_eq_right hk]
  have hd : DifferentiableAt ℝ (fun y => c.B (c.X y) r.pole) c.z :=
    (c.B.differentiableAt.comp c.z (diff h.Xreg)).clm_apply (differentiableAt_const _)
  rw [D_mul _ (differentiableAt_const _) hd,D_const,zero_mul,add_zero,
    D_pair _ _ (diff h.Xreg) (differentiableAt_const _),D_const,map_zero,zero_add,h.velocity,
    map_smul,app_smul]
  linear_combination u c.z * c.B (c.N c.z) r.pole * r.sign hk

private theorem DD_const {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (x u v : U) (t : W) : D u (D v (fun _ => t)) x = 0 := by
  rw [show D v (fun _ => t) = fun _ => 0 by funext y; exact D_const y v t,D_const]

theorem theta_space (h : c.Frame) (i : Fin n) :
    D (c.e i) (D (c.e i) r.theta) c.z =
      -c.K * c.κ i * c.B (c.N c.z) r.pole - c.K * r.theta c.z := by
  unfold theta
  by_cases hk : c.K = 0
  · simp [hk,DD_const]
  simp only [ite_eq_right hk]
  have hd : ContDiffAt ℝ ∞ (fun y => c.B (c.X y) r.pole) c.z :=
    (c.B.contDiff.contDiffAt.comp c.z h.Xreg).clm_apply contDiffAt_const
  have he : D (c.e i) (D (c.e i) c.X) c.z = c.border i := by
    simpa [δ,acc] using h.gaussian i i
  rw [DD_mul _ _ contDiffAt_const hd,DD_pair _ _ _ h.Xreg contDiffAt_const,he,border]
  simp only [DD_const,D_const,map_zero,map_smul,map_sub,app_smul,app_sub]
  linear_combination -c.κ i * c.B (c.N c.z) r.pole * r.sign hk

end Chart.Radial

/-- Lemma 4.4. The proof includes the case K = 0 where ϑ′ = 1. -/
theorem lemma_4_4 (r : c.Radial) (f : Curvature c) (h : c.Motion u) :
    f.L r.theta =
      c.K * (u c.z + f.prime * f.value c.z) * c.B (c.N c.z) r.pole +
      c.K * f.prime * f.tr * r.theta c.z := by
  have he : ∑ i, f.w i * D (c.e i) (D (c.e i) r.theta) c.z =
      -c.K * f.value c.z * c.B (c.N c.z) r.pole - c.K * f.tr * r.theta c.z := by
    rw [← f.trace_eq h.toFrame,Curvature.tr,Finset.mul_sum,Finset.sum_mul,
      Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [r.theta_space h.toFrame]
    ring
  rw [Curvature.L,r.theta_time h,he]
  ring

end ParabolicCurvature.Evolution
