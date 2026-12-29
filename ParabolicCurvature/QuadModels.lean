import ParabolicCurvature.QuadSlab
import ParabolicCurvature.SphereGraph

/-! # The principal charts on the three space forms -/
noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis.Polar

open LabelFlow Continuation Space
open ParabolicCurvature.Evolution

variable {n : ℕ} {a b T t : ℝ} {F : (Fin n → ℝ) → ℝ}
    {u : ℝ → Ambient n → ℝ} {s : Ambient n → ℝ}
    {m : CurvedLaw} {R : RadialEquation F m} {Z : Geometry n m a b}
    {x : Directions n}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

open Real RoundSphere RadialEquation

def sphereModel (n : ℕ) (ha : 0 < a) (hb : b < π/2) : Model (spherical n ha hb) where
  K := 1
  μ := 1
  curv := Or.inl rfl
  sign := one_mul _
  metric _ _ := rfl
  pos s x := by
    rw [form_apply,Geometry.graph,spherical_point,quad,real_inner_self_eq_norm_sq,point_unit]
    ring
  tangent s x := by
    rw [form_apply,quad,spherical_tangent]
    ring

def hyperbolicModel (n : ℕ) (ha : 0 < a) (b : ℝ) : Model (hyperbolic n ha b) where
  K := -1
  μ := -1
  curv := Or.inr rfl
  sign := mul_one _
  metric _ _ := rfl
  pos _ x := HyperbolicMotion.point_unit _ x
  tangent := hyperbolic_tangent ha b

def lorentzianModel (n : ℕ) (m : CurvedLaw) (hm : m.σ = -1) (a b : ℝ) :
    Model (lorentzian n m hm a b) where
  K := 1
  μ := -1
  curv := Or.inl rfl
  sign := by rw [hm]; norm_num
  metric _ _ := rfl
  pos _ x := HyperbolicMotion.normal_unit _ x
  tangent := lorentzian_tangent hm a b

theorem sphere_support_value (ha : 0 < a) (hb : b < π/2) (s : Ambient n → ℝ)
    (x : Directions n) : ((sphereModel n ha hb).args s x).1 =
      sin (s x.val) * ((spherical n ha hb).tilt s x.val)⁻¹ := by
  change -(1 * axial ((spherical n ha hb).normal s x.val)) = _
  rw [normal_axial (Z:=spherical n ha hb) rfl contDiff_sin contDiff_cos,Real.deriv_cos]
  ring

theorem hyperbolic_support_value (ha : 0 < a) (b : ℝ) (s : Ambient n → ℝ)
    (x : Directions n) : ((hyperbolicModel n ha b).args s x).1 =
      sinh (s x.val) * ((hyperbolic n ha b).tilt s x.val)⁻¹ := by
  change -(-1 * axial ((hyperbolic n ha b).normal s x.val)) = _
  rw [normal_axial (Z:=hyperbolic n ha b) rfl contDiff_sinh contDiff_cosh,Real.deriv_cosh]
  ring

theorem lorentzian_support_value (hm : m.σ = -1) (a b : ℝ) (s : Ambient n → ℝ)
    (x : Directions n) : ((lorentzianModel n m hm a b).args s x).1 =
      cosh (s x.val) * ((lorentzian n m hm a b).tilt s x.val)⁻¹ := by
  change -(-1 * axial ((lorentzian n m hm a b).normal s x.val)) = _
  rw [lorentzian_support hm a b]
  ring

theorem normal_constant (Z : Geometry n m a b) {r : ℝ} (hr : r ∈ Icc a b)
    (x : Directions n) : Z.normal (fun _ => r) x.val = fderiv ℝ Z.chart (r,x.val) (1,0) := by
  have he : grad (fun _ => r) x.val = 0 := by simp [grad]
  have ht : Z.tilt (fun _ => r) x.val = 1 := by
    simp [Geometry.tilt,Geometry.denom,he,Real.sqrt_sq (Z.positive r hr).le,
      (Z.positive r hr).ne']
  rw [Geometry.normal,ht,he,smul_zero,inv_one]

theorem sphere_normal_constant (ha : 0 < a) (hb : b < π/2) {r : ℝ}
    (hr : r ∈ Icc a b) (x : Directions n) :
    (spherical n ha hb).normal (fun _ => r) x.val = RoundSphere.normal r x.val := by
  rw [normal_constant _ hr]
  change fderiv ℝ (surface sin cos) _ _ = _
  rw [surface_derivative contDiff_sin contDiff_cos,Real.deriv_sin,Real.deriv_cos]
  simp [RoundSphere.normal,sub_eq_add_neg]

theorem hyperbolic_normal_constant (ha : 0 < a) {r : ℝ}
    (hr : r ∈ Icc a b) (x : Directions n) :
    (hyperbolic n ha b).normal (fun _ => r) x.val = HyperbolicMotion.normal r x.val := by
  rw [normal_constant _ hr]
  change fderiv ℝ (surface sinh cosh) _ _ = _
  rw [surface_derivative contDiff_sinh contDiff_cosh,Real.deriv_sinh,Real.deriv_cosh]
  simp [HyperbolicMotion.normal]

theorem lorentzian_normal_constant (hm : m.σ = -1) {r : ℝ}
    (hr : r ∈ Icc a b) (x : Directions n) :
    (lorentzian n m hm a b).normal (fun _ => r) x.val = HyperbolicMotion.point r x.val := by
  rw [normal_constant _ hr]
  change fderiv ℝ (surface cosh sinh) _ _ = _
  rw [surface_derivative contDiff_cosh contDiff_sinh,Real.deriv_cosh,Real.deriv_sinh]
  simp [HyperbolicMotion.point]

theorem sphere_principal_iff {R : RadialEquation F .riemannian} (ha : 0 < a) (hb : b < π/2) :
    (spherical n ha hb).Principal R ↔
      ∀ s : Ambient n → ℝ, Newton.Smooth s → ∀ x : Directions n,
        data s x.val ∈ R.Ω → s x.val ∈ Icc a b →
        let Z := spherical n ha hb
        ∃ d : Fin n → Tangent x, Orthonormal ℝ (fun i => fderiv ℝ (Z.graph s) x.val (d i).val) ∧
          ∀ i, fderiv ℝ (Z.normal s) x.val (d i).val =
            R.κ (data s x.val) i • fderiv ℝ (Z.graph s) x.val (d i).val := by
  simp only [Geometry.Principal,spherical,warped,quad,sub_self,zero_mul,add_zero,
    orthonormal_iff_ite]


end ParabolicCurvature.Analysis.Polar
