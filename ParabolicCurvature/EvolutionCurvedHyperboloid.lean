import ParabolicCurvature.EvolutionCurvedEstimate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # The hyperbolic annulus and the degree zero extensions

All norms used to express compactness are Euclidean. The immersion,
normal and shape operator use the Minkowski metric. -/
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Evolution

open RoundSphere

variable {n : ℕ} {a b C ε : ℝ} {F : (Fin n → ℝ) → ℝ}

namespace HyperbolicMotion
open Real

variable {f : SphericalDatum n} {v x : Ambient (n+1)} {r : ℝ}

def point (r : ℝ) (u : Ambient n) :=
  sinh r • equator n u + cosh r • (pole n).val

def normal (r : ℝ) (u : Ambient n) :=
  cosh r • equator n u + sinh r • (pole n).val

def annulus (n : ℕ) (a b : ℝ) : Set (Ambient (n+1)) :=
  {x | quad (-1) x x = -1 ∧ axial x ∈ Icc (cosh a) (cosh b)}

theorem compact (n : ℕ) (a b : ℝ) : IsCompact (annulus n a b) := by
  apply (isCompact_closedBall (0 : Ambient (n+1)) (2*cosh b)).of_isClosed_subset
  · have hc : Continuous (fun x : Ambient (n+1) => quad (-1) x x) := by
      unfold quad axial; fun_prop
    have hu : Continuous (fun x : Ambient (n+1) => axial x) := by
      unfold axial; fun_prop
    exact (isClosed_eq hc continuous_const).inter (isClosed_Icc.preimage hu)
  rintro x ⟨he,hx⟩
  rw [Metric.mem_closedBall,dist_zero_right,← sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (by norm_num) (cosh_pos b).le)]
  rw [quad,real_inner_self_eq_norm_sq] at he
  have hh := pow_le_pow_left₀ ((cosh_pos a).le.trans hx.1) hx.2 2
  nlinarith only [he,hh,sq_nonneg (cosh b)]

theorem point_axial (r : ℝ) (u : Ambient n) : axial (point r u) = cosh r := by
  simp [axial,point,inner_add_right,real_inner_smul_right,orthogonal]

theorem normal_axial (r : ℝ) (u : Ambient n) : axial (normal r u) = sinh r := by
  simp [axial,normal,inner_add_right,real_inner_smul_right,orthogonal]

theorem point_unit (r : ℝ) (u : Directions n) :
    quad (-1) (point r u.val) (point r u.val) = -1 := by
  have hh : ⟪equator n u.val,(pole n).val⟫ = 0 := by
    rw [real_inner_comm,orthogonal]
  rw [quad,point_axial,real_inner_self_eq_norm_sq]
  simp [point,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,hh]
  nlinarith only [cosh_sq_sub_sinh_sq r]

theorem normal_unit (r : ℝ) (u : Directions n) :
    quad (-1) (normal r u.val) (normal r u.val) = 1 := by
  have hh : ⟪equator n u.val,(pole n).val⟫ = 0 := by
    rw [real_inner_comm,orthogonal]
  rw [quad,normal_axial,real_inner_self_eq_norm_sq]
  simp [normal,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,hh]
  nlinarith only [cosh_sq_sub_sinh_sq r]

theorem point_orthogonal (r : ℝ) (u : Directions n) :
    quad (-1) (point r u.val) (normal r u.val) = 0 := by
  have hh : ⟪equator n u.val,(pole n).val⟫ = 0 := by
    rw [real_inner_comm,orthogonal]
  rw [quad,point_axial,normal_axial]
  simp [point,normal,inner_add_left,inner_add_right,real_inner_smul_right,
    real_inner_smul_left,orthogonal,hh]
  ring

theorem radial_eq (r : ℝ) (u : Ambient n) :
    RoundSphere.radial (point r u) = sinh r • normal r u := by
  change axial (point r u) • point r u - _ = _
  rw [point_axial,point,normal,smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,
    mul_comm (cosh r) (sinh r),add_sub_assoc]
  have he : cosh r * cosh r = sinh r * sinh r + 1 := by
    nlinarith only [cosh_sq_sub_sinh_sq r]
  rw [he,add_smul,one_smul,add_sub_cancel_right]

theorem slice_weingarten (hr : 0 < sinh r) (u v : Ambient n) :
    fderiv ℝ (normal r) u v = (cosh r / sinh r) • fderiv ℝ (point r) u v := by
  have hh := (((equator n).toContinuousLinearMap.hasFDerivAt (x:=u)).fun_const_smul
    (sinh r)).add_const (cosh r • (pole n).val)
  have he := (((equator n).toContinuousLinearMap.hasFDerivAt (x:=u)).fun_const_smul
    (cosh r)).add_const (sinh r • (pole n).val)
  have h₁ : fderiv ℝ (point r) u v = sinh r • equator n v :=
    congrArg (fun L : Ambient n →L[ℝ] Ambient (n+1) => L v) hh.fderiv
  have h₂ : fderiv ℝ (normal r) u v = cosh r • equator n v :=
    congrArg (fun L : Ambient n →L[ℝ] Ambient (n+1) => L v) he.fderiv
  rw [h₁,h₂,smul_smul,div_mul_cancel₀ _ hr.ne']

def geodesic (x v : Ambient (n+1)) (t : ℝ) := cosh t • x + sinh t • v

theorem geodesic_unit (hx : quad (-1) x x = -1) (hv : quad (-1) v v = 1)
    (ho : quad (-1) v x = 0) (t : ℝ) :
    quad (-1) (geodesic x v t) (geodesic x v t) = -1 := by
  simp only [quad,geodesic,axial,inner_add_left,inner_add_right,
    real_inner_smul_right,real_inner_smul_left,real_inner_comm x v] at *
  linear_combination cosh t ^ 2 * hx + sinh t ^ 2 * hv +
    2 * cosh t * sinh t * ho - cosh_sq_sub_sinh_sq t

def project (k : ℝ) (x : Ambient (n+1)) := (√(k * quad (-1) x x))⁻¹ • x

theorem project_eq {k : ℝ} (h : k * quad (-1) x x = 1) : project k x = x := by
  rw [project,h,Real.sqrt_one,inv_one,one_smul]

theorem project_smul {k t : ℝ} (h : k * quad (-1) x x = 1) (ht : 0 < t) :
    project k (t • x) = x := by
  have hh : k * quad (-1) (t • x) (t • x) = t^2 := by
    simp only [quad,axial,real_inner_smul_right,real_inner_smul_left] at *
    linear_combination t ^ 2 * h
  rw [project,hh,Real.sqrt_sq ht.le,inv_smul_smul₀ ht.ne']

theorem project_smooth {k : ℝ} (h : k * quad (-1) x x = 1) :
    ContDiffAt ℝ ∞ (project k) x := by
  have hh : ContDiffAt ℝ ∞ (fun y : Ambient (n+1) => k * quad (-1) y y) x := by
    unfold quad axial
    have he : ContDiffAt ℝ ∞ (fun v : Ambient (n+1) => ⟪(pole n).val,v⟫) x :=
      (innerSL ℝ (pole n).val).contDiff.contDiffAt
    have ht : ContDiffAt ℝ ∞ (fun v : Ambient (n+1) => ⟪v,v⟫) x :=
      (innerSL ℝ).contDiff.contDiffAt.clm_apply contDiffAt_id
    exact contDiffAt_const.mul (ht.add ((contDiffAt_const.mul he).mul he))
  exact ((hh.sqrt (h.trans_ne one_ne_zero)).inv
    (by change √(k * quad (-1) x x) ≠ 0; simp [h])).smul contDiffAt_id

def prescribed (f : SphericalDatum n) (p : Args (Ambient (n+1))) :=
  -(f (p.1,project (-1) p.2.1,project 1 p.2.2))⁻¹

theorem prescribed_eq (s : ℝ) (hx : quad (-1) x x = -1) (hv : quad (-1) v v = 1) :
    prescribed f (s,x,v) = -(f (s,x,v))⁻¹ := by
  have he : -1 * quad (-1) x x = 1 := by rw [hx]; norm_num
  have hu : 1 * quad (-1) v v = 1 := by rw [one_mul,hv]
  simp only [prescribed,project_eq he,project_eq hu]

/-- Along a unit speed hyperbolic geodesic through x, the ambient
acceleration at zero is x. The derivative in that direction vanishes
for a degree zero extension. -/
theorem geodesic_hessian {g : Ambient (n+1) → ℝ} (hg : ContDiffAt ℝ ∞ g x)
    (hz : fderiv ℝ g x x = 0) (v : Ambient (n+1)) :
    deriv (deriv (fun t => g (geodesic x v t))) 0 = fderiv ℝ (fderiv ℝ g) x v v := by
  let c := geodesic x v
  let d (t : ℝ) := sinh t • x + cosh t • v
  have hc (t : ℝ) : HasDerivAt c (d t) t :=
    ((Real.hasDerivAt_cosh t).smul_const x).add ((Real.hasDerivAt_sinh t).smul_const v)
  have hc₀ : c 0 = x := by simp [c,geodesic]
  have hd₀ : d 0 = v := by simp [d]
  have hd : HasDerivAt d x 0 := by
    simpa using! (((Real.hasDerivAt_sinh 0).smul_const x).add
      ((Real.hasDerivAt_cosh 0).smul_const v))
  have he : deriv (g ∘ c) =ᶠ[𝓝 0] fun t => fderiv ℝ g (c t) (d t) := by
    have ht : Tendsto c (𝓝 0) (𝓝 x) := hc₀ ▸ (hc 0).continuousAt
    filter_upwards [ht.eventually (nearby hg)] with t h
    exact (h.hasFDerivAt.comp_hasDerivAt t (hc t)).deriv
  have hD : DifferentiableAt ℝ (fderiv ℝ g) (c 0) := by
    rw [hc₀]
    exact diff (hg.fderiv_right (m:=∞) (by simp))
  change deriv (deriv (g ∘ c)) 0 = _
  rw [he.deriv_eq]
  have hh := ((hD.hasFDerivAt.comp_hasDerivAt 0 (hc 0)).clm_apply hd).deriv
  simpa only [Function.comp_apply,hc₀,hd₀,hz,zero_add,add_zero] using hh

end HyperbolicMotion

end ParabolicCurvature.Evolution
