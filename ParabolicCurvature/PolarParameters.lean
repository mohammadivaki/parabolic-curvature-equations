import ParabolicCurvature.PolarReconstruct
import ParabolicCurvature.PolarCritical
import ParabolicCurvature.DeSitterCoordinates

/-! # Compact parameters for reconstructing the second jets of radial graphs -/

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

/-- The gradient is divided by the warping function. Its norm is determined by the tilt. -/
abbrev ParameterBox (n : ℕ) (a b ℓ L : ℝ) :=
  Directions n × Icc a b × Icc ℓ L × closedBall (0 : Ambient n) (|L|+1) ×
    (Fin n → Directions n)

def parameterSet (m : CurvedLaw) (_w : ℝ → ℝ) (n : ℕ) (a b ℓ L : ℝ) :
    Set (ParameterBox n a b ℓ L) :=
  {u | ⟪u.1.val,u.2.2.2.1.val⟫ = 0 ∧
    u.2.2.1.val^2 = 1 + m.σ * ⟪u.2.2.2.1.val,u.2.2.2.1.val⟫ ∧
    Newton.Frame u.1.val (fun i => (u.2.2.2.2 i).val)}

abbrev JetParameters (m : CurvedLaw) (w : ℝ → ℝ) (n : ℕ) (a b ℓ L : ℝ) :=
  ↥(parameterSet m w n a b ℓ L)


theorem frame_closed {Y : Type*} [TopologicalSpace Y] {X : Y → Ambient n}
    {E : Y → Fin n → Ambient n} (hx : Continuous X) (he : Continuous E) :
    IsClosed {y | Newton.Frame (X y) (E y)} := by
  have hh (i : Fin n) : Continuous (fun y => E y i) := (continuous_apply i).comp he
  have hf (u : Ambient n) (e : Fin n → Ambient n) : Newton.Frame u e ↔
      ‖u‖ = 1 ∧ (∀ i, ⟪u,e i⟫ = 0) ∧ (∀ i j, ⟪e i,e j⟫ = if i = j then 1 else 0) ∧
        ∀ v, (∑ i, ⟪e i,v⟫ • e i) = Newton.project u v :=
    ⟨fun h => ⟨h.unit,h.normal,h.orth,h.expansion⟩,
      fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩⟩
  simp only [hf,ofPred_and,ofPred_forall]
  refine (isClosed_eq hx.norm continuous_const).inter
    ((isClosed_iInter fun i => isClosed_eq (hx.inner (hh i)) continuous_const).inter
      ((isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_eq ((hh i).inner (hh j)) continuous_const).inter (isClosed_iInter fun v => ?_)))
  exact isClosed_eq (continuous_finsetSum _ fun i _ =>
    (show Continuous (fun y => ⟪E y i, v⟫ • E y i) by fun_prop))
    (show Continuous (fun y => Newton.project (X y) v) by unfold Newton.project; fun_prop)

instance compactJetParameters : CompactSpace (JetParameters m w n a b ℓ L) := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  have hx : Continuous (fun u : ParameterBox n a b ℓ L => u.1.val) := by fun_prop
  have hp : Continuous (fun u : ParameterBox n a b ℓ L => u.2.2.2.1.val) := by fun_prop
  have hv : Continuous (fun u : ParameterBox n a b ℓ L => u.2.2.1.val) := by fun_prop
  have he : Continuous (fun u : ParameterBox n a b ℓ L => fun i => (u.2.2.2.2 i).val) := by fun_prop
  simp only [parameterSet,ofPred_and]
  exact (isClosed_eq (hx.inner hp) continuous_const).inter
    ((isClosed_eq (hv.pow 2) (continuous_const.add
      (continuous_const.mul (hp.inner hp)))).inter (frame_closed hx he))

namespace JetParameters

variable (u : JetParameters m w n a b ℓ L)

def direction := u.val.1
def height := u.val.2.1.val
def angle := u.val.2.2.1.val
def scaled := u.val.2.2.2.1.val
def frame : Fin n → Ambient n := fun i => (u.val.2.2.2.2 i).val
def gradient : Ambient n := w u.height • u.scaled

theorem height_mem : u.height ∈ Icc a b := u.val.2.1.prop
theorem angle_mem : u.angle ∈ Icc ℓ L := u.val.2.2.1.prop
theorem angle_pos (hℓ : 0 < ℓ) : 0 < u.angle := hℓ.trans_le u.angle_mem.1
theorem principal_frame : Newton.Frame u.direction.val u.frame := u.prop.2.2
theorem gradient_mem : u.gradient ∈ Tangent u.direction :=
  (Tangent u.direction).smul_mem _ (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr u.prop.1)

theorem angle_sq : w u.height ^ 2 * u.angle ^ 2 =
    w u.height ^ 2 + m.σ * ⟪u.gradient,u.gradient⟫ := by
  have hv : u.angle ^ 2 = 1 + m.σ * ⟪u.scaled,u.scaled⟫ := u.prop.2.1
  rw [hv,gradient,real_inner_smul_left,real_inner_smul_right]
  ring

end JetParameters

namespace JetParameters

variable {u : JetParameters m w n a b ℓ L}

@[fun_prop] theorem continuous_direction :
    Continuous (direction (m:=m) (w:=w) (n:=n) (a:=a) (b:=b) (ℓ:=ℓ) (L:=L)) := by
  unfold direction
  fun_prop

@[fun_prop] theorem continuous_height :
    Continuous (height (m:=m) (w:=w) (n:=n) (a:=a) (b:=b) (ℓ:=ℓ) (L:=L)) := by
  unfold height
  fun_prop

@[fun_prop] theorem continuous_angle :
    Continuous (angle (m:=m) (w:=w) (n:=n) (a:=a) (b:=b) (ℓ:=ℓ) (L:=L)) := by
  unfold angle
  fun_prop

@[fun_prop] theorem continuous_scaled :
    Continuous (scaled (m:=m) (w:=w) (n:=n) (a:=a) (b:=b) (ℓ:=ℓ) (L:=L)) := by
  unfold scaled
  fun_prop

@[fun_prop] theorem continuous_frame :
    Continuous (frame (m:=m) (w:=w) (n:=n) (a:=a) (b:=b) (ℓ:=ℓ) (L:=L)) := by
  unfold frame
  fun_prop

theorem continuous_gradient (W : Warping w d J) (hJ : Icc a b ⊆ J) :
    Continuous (gradient (m:=m) (w:=w) (n:=n) (a:=a) (b:=b) (ℓ:=ℓ) (L:=L)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  exact ((W.smooth _ (hJ t.height_mem)).1.continuousAt.comp continuous_height.continuousAt).smul
    continuous_scaled.continuousAt

def primal (d : ℝ → ℝ) (z : JetParameters m w n a b ℓ L × (Fin n → ℝ)) : Point n :=
  reconstruct m.σ (w z.1.height) (d z.1.height) z.1.angle z.1.height
    z.1.direction.val z.1.gradient z.1.frame z.2

theorem continuous_primal (W : Warping w d J) (hJ : Icc a b ⊆ J) (hℓ : 0 < ℓ) :
    Continuous (primal (m:=m) (w:=w) (n:=n) (a:=a) (b:=b) (ℓ:=ℓ) (L:=L) d) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have hu : ContinuousAt (fun y : JetParameters m w n a b ℓ L × (Fin n → ℝ) =>
      y.1.height) z := (continuous_height.comp continuous_fst).continuousAt
  obtain ⟨hw,hd⟩ := W.smooth _ (hJ z.1.height_mem)
  exact reconstruct_cont m.σ (hw.continuousAt.comp_of_eq hu rfl) (hd.continuousAt.comp_of_eq hu rfl)
    (continuous_angle.comp continuous_fst).continuousAt hu
    (continuous_subtypeVal.comp (continuous_direction.comp continuous_fst)).continuousAt
    ((continuous_gradient W hJ).comp continuous_fst).continuousAt
    (continuous_frame.comp continuous_fst).continuousAt continuous_snd.continuousAt
    (W.pos _ (hJ z.1.height_mem)).1 (z.1.angle_pos hℓ)

variable (u : JetParameters m w n a b ℓ L) (κ : Fin n → ℝ)

theorem primal_tangential : tangential (primal d (u,κ)) = u.gradient :=
  tangential_eq (unit_norm u.direction)
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.gradient_mem)

theorem primal_den : den m w (primal d (u,κ)) = w u.height ^ 2 * u.angle ^ 2 := by
  rw [den,primal_tangential,u.angle_sq]
  rfl

theorem primal_tilt (hw : 0 < w u.height) (hv : 0 < u.angle) :
    tilt m w (primal d (u,κ)) = u.angle := by
  rw [tilt,primal_den,← mul_pow,Real.sqrt_sq (mul_pos hw hv).le]
  exact mul_div_cancel_left₀ _ hw.ne'

theorem primal_shape (hw : 0 < w u.height) (hv : 0 < u.angle) :
    shape m w d (primal d (u,κ)) =
      shapeJet m.σ (w u.height) (d u.height) u.angle (primal d (u,κ)) := by
  rw [shape,primal_tangential,primal_tilt u κ hw hv]
  rfl

theorem primal_mem (W : Warping w d J) (hJ : Icc a b ⊆ J) (hℓ : 0 < ℓ)
    (hκ : κ ∈ gammaPlus n) : primal d (u,κ) ∈ admissible m w d J n := by
  have hw := (W.pos _ (hJ u.height_mem)).1
  have hv := u.angle_pos hℓ
  have hx : u.direction.val ≠ 0 :=
    norm_ne_zero_iff.mp ((unit_norm u.direction).trans_ne one_ne_zero)
  refine ⟨⟨hx,hJ u.height_mem,?_⟩,?_⟩
  · rw [primal_den]
    positivity
  · rw [primal_shape u κ hw hv]
    have hσ : m.σ^2 = 1 := by cases m <;> norm_num [CurvedLaw.σ]
    exact reconstruct_rootDomain hσ hw hv u.angle_sq u.gradient_mem _ _ u.principal_frame hκ

end JetParameters

theorem scale_norm_le {q : Ambient n} {v : ℝ} (hv : 0 < v) (hvL : v ≤ L)
    (hq : v^2 = 1 + m.σ * ⟪q,q⟫) : ‖q‖ ≤ |L| + 1 := by
  have hL := hv.trans_le hvL
  rw [real_inner_self_eq_norm_sq] at hq
  rw [abs_of_pos hL]
  have h₁ := pow_le_pow_left₀ hv.le hvL 2
  cases m <;> norm_num [CurvedLaw.σ] at hq <;> nlinarith [norm_nonneg q]

theorem scale_sq {q : Ambient n} {v c : ℝ} (hc : 0 < c)
    (hv : c ^ 2 * v ^ 2 = c ^ 2 + m.σ * ⟪q,q⟫) :
    v^2 = 1 + m.σ * ⟪c⁻¹ • q,c⁻¹ • q⟫ := by
  rw [real_inner_smul_left,real_inner_smul_right]
  field_simp
  linear_combination hv

theorem parameters_exist {r v : ℝ} {e : Fin n → Ambient n} {p : Ambient n}
    (hr : r ∈ Icc a b) (hw : 0 < w r) (ht : v ∈ Icc ℓ L) (hv : 0 < v)
    (hp : p ∈ Tangent x) (he : Newton.Frame x.val e)
    (hval : w r ^ 2 * v ^ 2 = w r ^ 2 + m.σ * ⟪p,p⟫) :
    ∃ u : JetParameters m w n a b ℓ L,
      u.direction = x ∧ u.height = r ∧ u.angle = v ∧ u.gradient = p ∧ u.frame = e := by
  let q := (w r)⁻¹ • p
  have hq : v^2 = 1 + m.σ * ⟪q,q⟫ := scale_sq hw hval
  have hn : q ∈ closedBall (0 : Ambient n) (|L|+1) := by
    rw [mem_closedBall,dist_zero_right]
    exact scale_norm_le hv ht.2 hq
  have hi (i : Fin n) : e i ∈ sphere (0 : Ambient n) 1 := by
    have hh := he.orth i i
    rw [ite_eq_left rfl,real_inner_self_eq_norm_sq] at hh
    rw [mem_sphere,dist_zero_right]
    nlinarith [norm_nonneg (e i)]
  let t : ParameterBox n a b ℓ L :=
    (x,⟨r,hr⟩,⟨v,ht⟩,⟨q,hn⟩,fun i => ⟨e i,hi i⟩)
  have ht' : t ∈ parameterSet m w n a b ℓ L :=
    ⟨Submodule.mem_orthogonal_singleton_iff_inner_right.mp ((Tangent x).smul_mem _ hp),hq,he⟩
  exact ⟨⟨t,ht'⟩,rfl,rfl,rfl,smul_inv_smul₀ hw.ne' p,rfl⟩

theorem shape_data (m : CurvedLaw) (w d : ℝ → ℝ) (s : Ambient n → ℝ) (x : Directions n) :
    shape m w d (data s x.val) =
      shapeJet m.σ (w (s x.val)) (d (s x.val)) (tilt m w (data s x.val)) (data s x.val) := by
  rw [shape,tangential_data]
  rfl

theorem data_frame (hz : data s x.val ∈ admissible m w d J n) :
    ∃ e, Newton.Frame x.val e ∧ compression (shape m w d (data s x.val)) e =
      Matrix.diagonal (eigen (shape m w d (data s x.val))) := by
  obtain ⟨_,_,e,he,hκ⟩ := eigen_frame hz.2
  have hn : (shape m w d (data s x.val)).1.1 = x.val := rfl
  rw [unitNormal,hn,unit_norm,inv_one,one_smul] at he
  exact ⟨e,he,hκ⟩

theorem data_parameters (W : Warping w d J) (hs : Newton.Smooth s)
    (hr : s x.val ∈ Icc a b) (hz : data s x.val ∈ admissible m w d J n)
    (ht : tilt m w (data s x.val) ∈ Icc ℓ L) :
    ∃ u : JetParameters m w n a b ℓ L, u.direction = x ∧ u.height = s x.val ∧
      u.angle = tilt m w (data s x.val) ∧ u.gradient = (data s x.val).2 ∧
      compression (shape m w d (data s x.val)) u.frame =
        Matrix.diagonal (eigen (shape m w d (data s x.val))) ∧
      JetParameters.primal d (u,eigen (shape m w d (data s x.val))) = data s x.val := by
  have hw : 0 < w (s x.val) := (W.pos _ hz.1.2.1).1
  have hv := tilt_pos W hz.1
  have hσ : m.σ^2 = 1 := by cases m <;> norm_num [CurvedLaw.σ]
  have hval := tilt_sq W hz.1
  rw [tangential_data] at hval
  obtain ⟨e,he,hκ⟩ := data_frame hz
  obtain ⟨u,hx,hr',ht',hp,he'⟩ := parameters_exist hr hw ht hv (slope_mem s x) he hval
  refine ⟨u,hx,hr',ht',hp,by rw [he',hκ],?_⟩
  simp only [JetParameters.primal,hx,hr',ht',hp,he']
  rw [shape_data] at hκ ⊢
  exact reconstruct_data hs hσ hw hv hval he hκ

def graphJets {R : RadialEquation F .deSitterPower} (W : Warping w d J) (hJ : Icc a b ⊆ J)
    (hℓ : 0 < ℓ) (hΩ : R.Ω = admissible .deSitterPower w d J n)
    (hκ : R.κ = fun z => eigen (shape .deSitterPower w d z))
    (hbound : ∀ s : Ambient n → ℝ, Newton.Smooth s →
      (∀ x : Directions n, s x.val ∈ Icc a b) →
      (∀ x : Directions n, data s x.val ∈ admissible .deSitterPower w d J n) →
      ∀ x : Directions n, tilt .deSitterPower w (data s x.val) ∈ Icc ℓ L) :
    R.GraphJets a b (JetParameters .deSitterPower w n a b ℓ L) where
  jet := JetParameters.primal d
  continuous := (JetParameters.continuous_primal W hJ hℓ).continuousOn
  inside := by
    rintro ⟨u,κ⟩ h
    rw [hΩ]
    exact u.primal_mem κ W hJ hℓ h.2
  coordinates := by
    intro s hs hr hz x
    rw [hΩ] at hz
    obtain ⟨u,_,_,_,_,_,hu⟩ := data_parameters W hs (hr x) (hz x) (hbound s hs hr hz x)
    exact ⟨u,by rw [hκ]; exact hu⟩

end ParabolicCurvature.Analysis.Polar
