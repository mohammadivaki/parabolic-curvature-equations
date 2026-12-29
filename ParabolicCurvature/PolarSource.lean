import ParabolicCurvature.PolarCritical

/-! # The support, position and unit normal as functions of the first jet -/

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis.Polar

open InnerProductSpace Real RoundSphere ParabolicCurvature.Evolution

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

variable {n : ℕ} {a b : ℝ} {m : CurvedLaw} {s : Ambient n → ℝ}
    {x : Directions n} {Z : Geometry n m a b} {h k : Ambient n}

variable {z : Point n} {J : Set ℝ} {d : ℝ → ℝ}
    {f : SphericalDatum n} {g : Point n → ℝ}

namespace Geometry

def jetNormal (Z : Geometry n m a b) (z : Point n) :=
  fderiv ℝ Z.chart (z.1.2.1,z.1.1) ((Polar.tilt m Z.θ z)⁻¹,
    (-m.σ / (Polar.tilt m Z.θ z * Z.θ z.1.2.1^2)) • tangential z)

def jetArgs (Z : Geometry n m a b) (z : Point n) : Args (Ambient (n+1)) :=
  (Z.θ z.1.2.1 * (Polar.tilt m Z.θ z)⁻¹, Z.chart (z.1.2.1,z.1.1), Z.jetNormal z)

theorem jetArgs_constant (Z : Geometry n m a b) (x : Ambient n) (r : ℝ) (p : Ambient n)
    (A B : Short.Endomorphism n) :
    Z.jetArgs ((x,r,A),p) = Z.jetArgs ((x,r,B),p) := rfl

theorem jetArgs_pos (W : Warping Z.θ d J) (hz : z ∈ base m Z.θ J n) :
    0 < (Z.jetArgs z).1 :=
  mul_pos (W.pos _ hz.2.1).1 (inv_pos.mpr (tilt_pos W hz))

theorem jetNormal_unit (W : Warping Z.θ d J) (hz : z ∈ base m Z.θ J n)
    (hu : ‖z.1.1‖ = 1) (hr : z.1.2.1 ∈ Icc a b) :
    Z.metric (Z.jetNormal z) (Z.jetNormal z) = m.σ := by
  let x : Directions n := ⟨z.1.1,mem_sphere_zero_iff_norm.mpr hu⟩
  have ht : tangential z ∈ Tangent x :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (tangential_orthogonal z)
  have hθ := (Z.positive _ hr).ne'
  have hv := (tilt_pos W hz).ne'
  have hσ : m.σ ^ 2 = 1 := by cases m <;> norm_num [CurvedLaw.σ]
  rw [jetNormal,Z.pull _ hr x _ _ _ ((Tangent x).smul_mem _ ht)
    _ ((Tangent x).smul_mem _ ht),real_inner_smul_left,real_inner_smul_right]
  field_simp
  linear_combination -m.σ * Polar.tilt_sq W hz

theorem jetArgs_data (Z : Geometry n m a b) (s : Ambient n → ℝ) (x : Directions n) :
    Z.jetArgs (data s x.val) =
      (Z.θ (s x.val) * (Z.tilt s x.val)⁻¹, Z.graph s x.val, Z.normal s x.val) := by
  have ht : Polar.tilt m Z.θ (data s x.val) = Z.tilt s x.val := by
    rw [Polar.tilt,den,tangential_data,Quadric.gradient_of_data]
    rfl
  rw [jetArgs,jetNormal,ht,tangential_data,Quadric.gradient_of_data]
  rfl

theorem jetArgs_zero (Z : Geometry n m a b)
    (hp : z.2 = 0) (hr : z.1.2.1 ∈ Icc a b) :
    Z.jetArgs z = (Z.θ z.1.2.1,Z.chart (z.1.2.1,z.1.1),Z.radial z.1.2.1 z.1.1) := by
  have hg : tangential z = 0 := by simp [tangential,hp]
  have ht : Polar.tilt m Z.θ z = 1 := by
    have hh := Z.positive _ hr
    rw [Polar.tilt,den,hg,inner_zero_left,mul_zero,add_zero,sqrt_sq hh.le,div_self hh.ne']
  rw [jetArgs,jetNormal,hg,smul_zero,ht,inv_one,mul_one]
  rfl

end Geometry

theorem Quadric.jetArgs_smooth (Q : Quadric Z) (W : Warping Z.θ d J)
    (hz : z ∈ base m Z.θ J n) : ContDiffAt ℝ ∞ Z.jetArgs z := by
  have hw := (height_smooth W hz.2.1).1
  have hv := tilt_smooth W hz
  have hv' := (tilt_pos W hz).ne'
  have hu := hv.inv hv'
  have hy : ContDiffAt ℝ ∞ (fun z : Point n => (z.1.2.1,z.1.1)) z := by fun_prop
  have hc : ContDiff ℝ ∞ Z.chart := Q.chart.symm ▸ surface_smooth n Q.smooth Q.smoothβ
  have hf := (hc.contDiffAt.fderiv_right (m:=∞) (by simp)).comp z hy
  have hh := (contDiffAt_const (c:=-m.σ)).div (hv.mul (hw.pow 2))
    (mul_ne_zero hv' (pow_ne_zero 2 (W.pos _ hz.2.1).1.ne'))
  exact (hw.mul hu).prodMk ((hc.contDiffAt.comp z hy).prodMk
    (hf.clm_apply (hu.prodMk (hh.smul tangent_smooth.contDiffAt))))

/-- The extension to the open set of jets agrees with the prescribed
function throughout the annulus for all angular gradients. -/
structure SourceRealization (Z : Geometry n m a b) (J : Set ℝ) (f : SphericalDatum n)
    (g : Point n → ℝ) : Prop where
  source : RadialSource m Z.θ J g
  eq : ∀ z ∈ base m Z.θ J n, ‖z.1.1‖ = 1 → z.1.2.1 ∈ Icc a b → g z = f (Z.jetArgs z)

theorem SourceRealization.datum (H : SourceRealization Z J f g) (s : Ambient n → ℝ)
    (x : Directions n) (hz : data s x.val ∈ base m Z.θ J n) (hr : s x.val ∈ Icc a b) :
    g (data s x.val) =
      f (Z.θ (s x.val) * (Z.tilt s x.val)⁻¹, Z.graph s x.val, Z.normal s x.val) := by
  rw [H.eq _ hz (norm_eq_of_mem_sphere x) hr,Z.jetArgs_data]

theorem SourceRealization.critical (H : SourceRealization Z J f g)
    (hz : z ∈ base m Z.θ J n) (hu : ‖z.1.1‖ = 1)
    (hp : z.2 = 0) (hr : z.1.2.1 ∈ Icc a b) :
    g z = f (Z.θ z.1.2.1,Z.chart (z.1.2.1,z.1.1),Z.radial z.1.2.1 z.1.1) := by
  rw [H.eq _ hz hu hr,Z.jetArgs_zero hp hr]

end ParabolicCurvature.Analysis.Polar
