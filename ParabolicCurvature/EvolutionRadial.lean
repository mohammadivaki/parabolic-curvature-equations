import ParabolicCurvature.EvolutionCommutation

/-! # The conformal radial field and the cap support

In the hyperquadric model the radial field is b + ϑ′ X with constant b.
The component in the direction X drops out of all intrinsic derivatives.
For K = 0 the field is the position vector up to translation. -/
noncomputable section
open Filter Topology
open scoped ContDiff

namespace ParabolicCurvature.Evolution

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

namespace Chart

variable {c : Chart n U V} {u : U → ℝ}

structure Radial (c : Chart n U V) where
  b : V
  pole : V
  μ : ℝ
  sign : c.K ≠ 0 → μ * c.σ = c.K
  tangent : c.K ≠ 0 → c.B (b + (μ * c.B (c.X c.z) pole) • c.X c.z) (c.X c.z) = 0

namespace Radial
variable (r : c.Radial)

def theta (y : U) := if c.K = 0 then 1 else r.μ * c.B (c.X y) r.pole

def W (y : U) := r.b + r.theta y • c.X y

def s (y : U) := c.σ * c.B (r.W y) (c.N y)

/-- The components of ϑ∇r. -/
def rho (i : Fin n) := c.σ * c.B (r.W c.z) (c.E i)

theorem theta_reg (h : c.Frame) : ContDiffAt ℝ ∞ r.theta c.z := by
  unfold theta
  split_ifs
  · exact contDiffAt_const
  exact contDiffAt_const.mul ((c.B.contDiff.contDiffAt.comp c.z h.Xreg).clm_apply contDiffAt_const)

theorem W_reg (h : c.Frame) : ContDiffAt ℝ ∞ r.W c.z :=
  contDiffAt_const.add ((r.theta_reg h).smul h.Xreg)

theorem s_reg (h : c.Frame) : ContDiffAt ℝ ∞ r.s c.z :=
  contDiffAt_const.mul ((c.B.contDiff.contDiffAt.comp c.z (r.W_reg h)).clm_apply h.Nreg)

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
theorem tangent_K : c.K * c.B (r.W c.z) (c.X c.z) = 0 := by
  by_cases hk : c.K = 0
  · simp [hk]
  · simp only [W,theta,ite_eq_right hk,r.tangent hk,mul_zero]

theorem DW {x : U} (v : U) (hx : DifferentiableAt ℝ c.X x)
    (ht : DifferentiableAt ℝ r.theta x) :
    D v r.W x = r.theta x • D v c.X x + D v r.theta x • c.X x := by
  have hd : DifferentiableAt ℝ (fun y => r.theta y • c.X y) x := ht.smul hx
  unfold W
  rw [D,fderiv_fun_add (differentiableAt_const r.b) hd,fderiv_fun_const,zero_add]
  exact D_smul _ ht hx

theorem Ds (h : c.Frame) (v : U) :
    D v r.s =ᶠ[𝓝 c.z] fun y =>
      c.σ * (c.B (r.W y) (D v c.N y) + r.theta y * c.B (D v c.X y) (c.N y)) := by
  have hr : ∀ᶠ y in 𝓝 c.z, D v r.theta y * c.B (c.X y) (c.N y) = 0 := by
    by_cases hk : c.K = 0
    · unfold theta
      simp [hk]
    filter_upwards [h.radial hk] with y hy
    rw [hy,mul_zero]
  filter_upwards [hr,nearby h.Xreg,nearby h.Nreg,nearby (r.W_reg h),nearby (r.theta_reg h)]
    with y hy hx hn hw ht
  have hd : DifferentiableAt ℝ (fun z => c.B (r.W z) (c.N z)) y :=
    (c.B.differentiableAt.comp y hw).clm_apply hn
  unfold s
  rw [D_mul _ (differentiableAt_const _) hd,D_const,zero_mul,add_zero,D_pair _ _ hw hn,
    r.DW v hx ht]
  simp only [map_add,map_smul,app_add,app_smul,hy,add_zero]

theorem support_time (h : c.Motion u) :
    D c.t r.s c.z = c.σ * r.theta c.z * u c.z - ∑ i, D (c.e i) u c.z * r.rho i := by
  have he := (r.Ds h.toFrame c.t).self_of_nhds
  rw [he]
  dsimp only
  rw [h.normal_velocity,h.velocity,map_add,map_sum,map_smul,map_smul,
    app_smul,h.unit.self_of_nhds,smul_eq_mul]
  have hrad : -(c.K * u c.z) * c.B (r.W c.z) (c.X c.z) = 0 := by
    linear_combination -u c.z * r.tangent_K
  rw [hrad,add_zero,mul_add,Finset.mul_sum]
  have hvel : c.σ * (r.theta c.z * (c.σ * u c.z * c.σ)) = c.σ * r.theta c.z * u c.z := by
    linear_combination c.σ * r.theta c.z * u c.z * h.sign
  rw [hvel,add_comm,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,rho]
  ring

theorem support_D (h : c.Frame) (i : Fin n) :
    D (c.e i) r.s =ᶠ[𝓝 c.z] fun y => c.σ * c.B (r.W y) (D (c.e i) c.N y) := by
  filter_upwards [r.Ds h (c.e i),h.perp i] with y hy hh
  simpa only [hh,mul_zero,add_zero] using hy

theorem support_first (h : c.Frame) (i : Fin n) :
    D (c.e i) r.s c.z = c.κ i * r.rho i := by
  have he := (r.support_D h i).self_of_nhds
  simp only [h.Ni,map_smul,smul_eq_mul] at he
  rw [he,rho]
  ring

theorem support_second (h : c.Frame) (i j : Fin n) :
    D (c.e j) (D (c.e i) r.s) c.z =
      (c.σ * r.theta c.z * c.κ i - c.σ * r.s c.z * c.κ i^2) * δ i j +
      ∑ l, D (c.e j) (c.A l i) c.z * r.rho l := by
  have hw := diff (r.W_reg h)
  have hn := diff (regD h.Nreg (c.e i))
  have hd : DifferentiableAt ℝ (fun y => c.B (r.W y) (D (c.e i) c.N y)) c.z :=
    (c.B.differentiableAt.comp c.z hw).clm_apply hn
  rw [D_congr _ (r.support_D h i),D_mul _ (differentiableAt_const _) hd,D_const,zero_mul,add_zero,
    D_pair _ _ hw hn,r.DW _ (diff h.Xreg) (diff (r.theta_reg h)),h.Ni,h.normal_second,h.gaussian]
  have hx : D (c.e j) r.theta c.z * c.B (c.X c.z) (c.E i) = 0 := by
    by_cases hk : c.K = 0
    · unfold theta
      simp [hk]
    rw [h.sym,show c.B (c.E i) (c.X c.z) = 0 from (h.radialE hk i).self_of_nhds,mul_zero]
  have he : δ j i = δ i j := by simp [δ,eq_comm]
  change c.σ * (c.B (r.W c.z) _ + c.B (r.theta c.z • c.E j +
    D (c.e j) r.theta c.z • c.X c.z) (c.κ i • c.E i)) = _
  rw [map_smul (c.B (r.theta c.z • c.E j + D (c.e j) r.theta c.z • c.X c.z))]
  simp only [border,map_add,map_smul,map_sub,app_add,app_smul,map_sum,smul_eq_mul,
    h.basis,hx,he,r.tangent_K]
  have hsum : ∑ l, D (c.e j) (c.A l i) c.z * r.rho l =
      c.σ * ∑ l, D (c.e j) (c.A l i) c.z * c.B (r.W c.z) (c.E l) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [rho]; ring
  rw [hsum,s]
  ring

end Radial
end Chart

end ParabolicCurvature.Evolution
