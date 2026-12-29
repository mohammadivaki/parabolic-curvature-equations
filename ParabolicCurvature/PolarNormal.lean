import ParabolicCurvature.PolarParameters

/-! # Position, normal and principal vectors on the compact parameter space -/

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis.Polar

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

variable {n : ℕ} {a b ℓ L : ℝ} {w d : ℝ → ℝ} {J : Set ℝ} {m : CurvedLaw}
    {s : Ambient n → ℝ} {x : Directions n} {F : (Fin n → ℝ) → ℝ}

namespace JetParameters

variable (Z : Geometry n m a b) (u : JetParameters m Z.θ n a b ℓ L)

def position : Ambient (n+1) := Z.chart (u.height,u.direction.val)

def normal : Ambient (n+1) :=
  fderiv ℝ Z.chart (u.height,u.direction.val) (u.angle⁻¹,
    (-m.σ / (u.angle * Z.θ u.height ^ 2)) • u.gradient)

def angularFrame (i : Fin n) : Ambient n :=
  factor m.σ (Z.θ u.height) u.angle u.gradient (u.frame i)

def physicalFrame (i : Fin n) : Ambient (n+1) :=
  fderiv ℝ Z.chart (u.height,u.direction.val)
    (⟪u.gradient,angularFrame Z u i⟫,angularFrame Z u i)

theorem angularFrame_mem (i : Fin n) : angularFrame Z u i ∈ Tangent u.direction :=
  factor_tangent _ _ _ u.gradient_mem
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (u.principal_frame.normal i))

theorem physicalFrame_orth (hℓ : 0 < ℓ) (i j : Fin n) :
    Z.metric (physicalFrame Z u i) (physicalFrame Z u j) = if i = j then 1 else 0 := by
  rw [physicalFrame,physicalFrame,Z.pull _ u.height_mem u.direction _ _ _
    (angularFrame_mem Z u i) _ (angularFrame_mem Z u j)]
  exact (factor_metric (Z.positive _ u.height_mem) (u.angle_pos hℓ)
    u.angle_sq (u.frame i) (u.frame j)).trans (u.principal_frame.orth i j)

theorem normal_unit (hℓ : 0 < ℓ) : Z.metric (normal Z u) (normal Z u) = m.σ := by
  have hw := Z.positive _ u.height_mem
  have hv := u.angle_pos hℓ
  have hσ : m.σ^2 = 1 := by cases m <;> norm_num [CurvedLaw.σ]
  rw [normal,Z.pull _ u.height_mem u.direction _ _ _ ((Tangent u.direction).smul_mem _ u.gradient_mem)
    _ ((Tangent u.direction).smul_mem _ u.gradient_mem),real_inner_smul_left,real_inner_smul_right]
  field_simp
  have h := u.angle_sq
  linear_combination -m.σ * h

theorem normal_orthogonal (hℓ : 0 < ℓ) (i : Fin n) :
    Z.metric (normal Z u) (physicalFrame Z u i) = 0 := by
  have hw := Z.positive _ u.height_mem
  have hv := u.angle_pos hℓ
  rw [normal,physicalFrame,Z.pull _ u.height_mem u.direction _ _ _
    ((Tangent u.direction).smul_mem _ u.gradient_mem) _ (angularFrame_mem Z u i),
    real_inner_smul_left]
  field_simp
  ring

theorem continuous_chartPair : Continuous
    (fun t : JetParameters m Z.θ n a b ℓ L => (t.height,t.direction.val)) :=
  continuous_height.prodMk (continuous_subtypeVal.comp continuous_direction)

theorem continuous_position : Continuous (position (ℓ:=ℓ) (L:=L) Z) :=
  continuous_iff_continuousAt.mpr fun t =>
    (Z.smooth _ t.height_mem t.direction).continuousAt.comp_of_eq
      (continuous_chartPair Z).continuousAt rfl

theorem continuous_chartDerivative : Continuous
    (fun t : JetParameters m Z.θ n a b ℓ L => fderiv ℝ Z.chart (t.height,t.direction.val)) :=
  continuous_iff_continuousAt.mpr fun t =>
    ((Z.smooth _ t.height_mem t.direction).fderiv_right (m:=∞) (by simp)).continuousAt.comp_of_eq
      (continuous_chartPair Z).continuousAt rfl

theorem continuous_warp : Continuous
    (fun t : JetParameters m Z.θ n a b ℓ L => Z.θ t.height) :=
  continuous_iff_continuousAt.mpr fun t =>
    (Z.smoothθ _ t.height_mem).continuousAt.comp continuous_height.continuousAt

theorem continuous_grad : Continuous
    (fun t : JetParameters m Z.θ n a b ℓ L => t.gradient) :=
  (continuous_warp Z).smul continuous_scaled

theorem continuous_normal (hℓ : 0 < ℓ) : Continuous (normal (ℓ:=ℓ) (L:=L) Z) := by
  refine (continuous_chartDerivative Z).clm_apply
    ((continuous_angle.inv₀ (fun t => (t.angle_pos hℓ).ne')).prodMk ?_)
  exact (continuous_const.div (continuous_angle.mul ((continuous_warp Z).pow 2))
    (fun t => (mul_pos (t.angle_pos hℓ) (pow_pos (Z.positive _ t.height_mem) 2)).ne')).smul
      (continuous_grad Z)

theorem continuous_angularFrame (hℓ : 0 < ℓ) :
    Continuous (angularFrame (ℓ:=ℓ) (L:=L) Z) := by
  refine continuous_pi fun i => ?_
  have hi : Continuous (fun t : JetParameters m Z.θ n a b ℓ L => t.frame i) :=
    (continuous_apply i).comp continuous_frame
  have hw := continuous_warp (ℓ:=ℓ) (L:=L) Z
  have hv : Continuous (fun t : JetParameters m Z.θ n a b ℓ L => t.angle) := continuous_angle
  have hg := continuous_grad (ℓ:=ℓ) (L:=L) Z
  have hc : Continuous (fun t : JetParameters m Z.θ n a b ℓ L =>
      m.σ / (Z.θ t.height ^ 2 * t.angle * (1+t.angle))) := by
    refine continuous_const.div (((hw.pow 2).mul hv).mul (continuous_const.add hv)) (fun t => ?_)
    have ha := Z.positive _ t.height_mem
    have hb := t.angle_pos hℓ
    exact (mul_pos (mul_pos (pow_pos ha 2) hb) (add_pos one_pos hb)).ne'
  simp only [angularFrame,factor_apply]
  exact (hw.inv₀ (fun t => (Z.positive _ t.height_mem).ne')).smul
    (hi.sub ((hc.mul (hg.inner hi)).smul hg))

theorem continuous_physicalFrame (hℓ : 0 < ℓ) :
    Continuous (physicalFrame (ℓ:=ℓ) (L:=L) Z) := by
  refine continuous_pi fun i => ?_
  have hi := (continuous_apply i).comp (continuous_angularFrame (L:=L) Z hℓ)
  exact (continuous_chartDerivative Z).clm_apply (((continuous_grad Z).inner hi).prodMk hi)

theorem position_data (hx : u.direction = x) (hr : u.height = s x.val) :
    position Z u = Z.graph s x.val := by rw [position,hx,hr]; rfl

theorem normal_data (hx : u.direction = x) (hr : u.height = s x.val)
    (ht : u.angle = tilt m Z.θ (data s x.val)) (hp : u.gradient = (data s x.val).2) :
    normal Z u = Z.normal s x.val := by
  rw [normal,hx,hr,ht,hp,tilt,den,tangential_data,Quadric.gradient_of_data]
  rfl

theorem physicalFrame_data (hx : u.direction = x) (hr : u.height = s x.val)
    (hp : u.gradient = (data s x.val).2) (A : Z.At s x) (i : Fin n) :
    physicalFrame Z u i = fderiv ℝ (Z.graph s) x.val (angularFrame Z u i) := by
  have hi := angularFrame_mem Z u i
  rw [hx] at hi
  rw [physicalFrame,hx,hr,hp,Quadric.gradient_of_data,grad_apply _ _ hi,A.derivative]

theorem normal_derivative_data {κ : Fin n → ℝ} (Q : Quadric Z) (A : Z.At s x)
    (hx : u.direction = x) (hr : u.height = s x.val)
    (ht : u.angle = tilt m Z.θ (data s x.val)) (hp : u.gradient = (data s x.val).2)
    (hd : d (s x.val) = deriv Z.θ (s x.val))
    (hκ : compression (shape m Z.θ d (data s x.val)) u.frame = Matrix.diagonal κ)
    (i : Fin n) : fderiv ℝ (Z.normal s) x.val (angularFrame Z u i) =
      κ i • physicalFrame Z u i := by
  have he := u.principal_frame
  rw [hx] at he
  have hv : tilt m Z.θ (data s x.val) = Z.tilt s x.val := by
    rw [tilt,den,tangential_data,Quadric.gradient_of_data]
    rfl
  rw [shape_data,hd,hv] at hκ
  have hf (j : Fin n) : u.frame j ∈ Tangent x :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (he.normal j)
  let P := factor m.σ (Z.θ (s x.val)) (Z.tilt s x.val) (grad s x.val)
  let D : Fin n → Tangent x := fun j =>
    ⟨P (u.frame j),factor_tangent _ _ _ (grad_tangent _ _) (hf j)⟩
  have hD (j k) : Z.metric (fderiv ℝ (Z.graph s) x.val (D j).val)
      (fderiv ℝ (Z.graph s) x.val (D k).val) = if j = k then 1 else 0 :=
    (A.metric_frame (hf j) (hf k)).trans (he.orth j k)
  have heq : angularFrame Z u i = (D i).val := by
    rw [angularFrame,hr,ht,hv,hp,Quadric.gradient_of_data]
  rw [physicalFrame_data Z u hx hr hp A,heq]
  obtain ⟨hg,hn⟩ := Q.normal_tangent A (D i).prop
  apply Q.frame_ext A D hD
  · rw [hg,Q.metric_smul,Q.graph_derivative_perp A (D i).prop,mul_zero]
  · rw [hn,Q.metric_smul,A.orthogonal (D i).prop,mul_zero]
  intro j
  have hij : Z.metric (fderiv ℝ (Z.normal s) x.val (D i).val)
      (fderiv ℝ (Z.graph s) x.val (D j).val) = Matrix.diagonal κ i j :=
    (Q.shape_frame A he i j).symm.trans (congrArg (fun M => M i j) hκ)
  rw [Q.metric_symm,hij,Q.metric_smul,hD,Matrix.diagonal_apply]
  by_cases h : i = j <;> simp [h,eq_comm]

open RoundSphere ParabolicCurvature.Evolution

def angularNormal : Ambient n :=
  deriv Z.θ u.height • u.direction.val - m.σ • u.scaled

def normalDirection : Ambient n :=
  ‖angularNormal Z u‖⁻¹ • angularNormal Z u

theorem angularNormal_inner :
    ⟪u.direction.val,angularNormal Z u⟫ = deriv Z.θ u.height := by
  have hp : ⟪u.direction.val,u.scaled⟫ = 0 := u.prop.1
  rw [angularNormal,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,unit_norm,hp]
  ring

theorem angularNormal_ne (hd : 0 < deriv Z.θ u.height) : angularNormal Z u ≠ 0 := by
  intro h
  have he := angularNormal_inner Z u
  rw [h,inner_zero_right] at he
  exact hd.ne he

theorem normalDirection_unit (hd : 0 < deriv Z.θ u.height) : ‖normalDirection Z u‖ = 1 := by
  have hp := norm_pos_iff.mpr (angularNormal_ne Z u hd)
  rw [normalDirection,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']

theorem normalDirection_positive (hd : 0 < deriv Z.θ u.height) :
    0 < ⟪u.direction.val,normalDirection Z u⟫ := by
  rw [normalDirection,real_inner_smul_right,angularNormal_inner]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (angularNormal_ne Z u hd))) hd

theorem continuous_angularNormal (Q : Quadric Z) :
    Continuous (angularNormal (ℓ:=ℓ) (L:=L) Z) :=
  (((smooth_radial_deriv Q.smooth).continuous.comp continuous_height).smul
    (continuous_subtypeVal.comp continuous_direction)).sub ((continuous_const (y:=m.σ)).smul continuous_scaled)

theorem continuous_normalDirection (Q : Quadric Z) (hd : ∀ r ∈ Icc a b, 0 < deriv Z.θ r) :
    Continuous (normalDirection (ℓ:=ℓ) (L:=L) Z) := by
  have hc := continuous_angularNormal (ℓ:=ℓ) (L:=L) Z Q
  exact (hc.norm.inv₀ (fun t => norm_ne_zero_iff.mpr
    (angularNormal_ne Z t (hd _ t.height_mem)))).smul hc

theorem scaled_normal (Q : Quadric Z) (hℓ : 0 < ℓ) :
    u.angle • normal Z u =
      equator n (angularNormal Z u) + deriv Q.β u.height • (pole n).val := by
  have hv := (u.angle_pos hℓ).ne'
  have hw := (Z.positive _ u.height_mem).ne'
  rw [normal,Q.chart,surface_derivative Q.smooth Q.smoothβ,
    smul_add,← map_smul,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,
    ← mul_assoc,mul_inv_cancel₀ hv,one_mul,← mul_assoc,mul_inv_cancel₀ hv,one_mul]
  have hs : u.angle * (Z.θ u.height * (-m.σ / (u.angle * Z.θ u.height ^ 2))) *
      Z.θ u.height = -m.σ := by field_simp
  rw [mul_assoc,gradient,smul_smul,hs,neg_smul,angularNormal,sub_eq_add_neg]

end JetParameters

end ParabolicCurvature.Analysis.Polar
