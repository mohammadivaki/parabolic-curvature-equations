import ParabolicCurvature.PolarInverseShape
import ParabolicCurvature.PolarParameters
import ParabolicCurvature.Height

/-! # The Euclidean support function in projective coordinates -/

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ChristoffelMinkowski.Short (Endomorphism)
open InnerProductSpace

namespace ParabolicCurvature.Analysis.Polar
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1000000

variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {z : Point n}

variable {m : CurvedLaw} {w d : ℝ → ℝ} {J : Set ℝ} {u : Ambient n → ℝ} {x : Directions n}
    {a b : ℝ}
open Real

def ratio (w d : ℝ → ℝ) (r : ℝ) := d r / w r

structure Projective (m : CurvedLaw) (w d : ℝ → ℝ) (J : Set ℝ) : Prop extends Warping w d J where
  derivative : ∀ r ∈ J, HasDerivAt w (d r) r
  quotient : ∀ r ∈ J, HasDerivAt (ratio w d) (-m.σ / w r ^ 2) r

theorem Projective.smooth_ratio (W : Projective m w d J) {r : ℝ} (hr : r ∈ J) :
    ContDiffAt ℝ ∞ (ratio w d) r :=
  (W.smooth _ hr).2.div (W.smooth _ hr).1 (W.pos _ hr).1.ne'

theorem Projective.second_ratio (W : Projective m w d J) {r : ℝ} (hr : r ∈ J) :
    HasDerivAt (fun t => -m.σ / w t ^ 2) (2*m.σ*d r / w r ^ 3) r := by
  have hw := (W.pos _ hr).1
  convert (hasDerivAt_const r (-m.σ)).div ((W.derivative r hr).pow 2) (pow_ne_zero _ hw.ne') using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem ratio_gradient (W : Projective m w d J) (hs : Newton.Smooth u) (hr : u x.val ∈ J) :
    (data (ratio w d ∘ u) x.val).2 = (-m.σ / w (u x.val)^2) • (data u x.val).2 := by
  rw [Quadric.gradient_of_data,Quadric.gradient_of_data,grad,grad,
    ((W.quotient _ hr).comp_hasFDerivAt x.val ((hs x).differentiableAt (by simp)).hasFDerivAt).fderiv,
    map_smul,smul_apply,smul_eq_mul]
  module

theorem ratio_hessian (W : Projective m w d J) (hs : Newton.Smooth u) (hr : u x.val ∈ J)
    (a b : Ambient n) :
    fderiv ℝ (fderiv ℝ (ratio w d ∘ u)) x.val b a =
      2*m.σ*d (u x.val)/w (u x.val)^3 * (fderiv ℝ u x.val b) * (fderiv ℝ u x.val a) +
      (-m.σ/w (u x.val)^2) * (fderiv ℝ (fderiv ℝ u) x.val b a) := by
  let R (t : ℝ) := -m.σ / w t ^ 2
  have he : fderiv ℝ (ratio w d ∘ u) =ᶠ[𝓝 x.val] (R ∘ u) • fderiv ℝ u := by
    filter_upwards [(hs x).continuousAt (W.isOpen.mem_nhds hr),
      ((hs x).of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)] with z hz hd
    exact ((W.quotient _ hz).comp_hasFDerivAt z (hd.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  have h₁ := (W.second_ratio hr).comp_hasFDerivAt x.val
    ((hs x).differentiableAt (by simp)).hasFDerivAt
  have h₂ := ((hs x).fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  unfold R at he
  rw [he.fderiv_eq,(h₁.smul h₂.hasFDerivAt).fderiv]
  simp only [add_apply,ContinuousLinearMap.smulRight_apply,smul_apply,
    smul_eq_mul,Function.comp_apply]
  ring

theorem ratio_form (W : Projective m w d J) (hs : Newton.Smooth u) (hr : u x.val ∈ J)
    {v : ℝ} (hv : 0 < v) (a : Ambient n) (ha : a ∈ Tangent x) (b : Ambient n) (hb : b ∈ Tangent x) :
    ⟪a,(Short.state (ratio w d ∘ u) x.val).2.2 b⟫ =
      v/w (u x.val)^2 * ⟪a,secondMap m.σ (w (u x.val)) (d (u x.val)) v
        (u x.val) (data u x.val).2 (data u x.val).1.2.2 b⟫ := by
  have ha' := Submodule.mem_orthogonal_singleton_iff_inner_right.mp ha
  have hb' := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hb
  have hw := (W.pos _ hr).1
  rw [Short.state_form _ _ _ _ ha' hb',secondMap_inner,Quadric.gradient_of_data,
    grad_apply _ _ ha,grad_apply _ _ hb,data,Short.state_form _ _ _ _ ha' hb',
    Newton.form,Newton.form,ratio_hessian W hs hr,
    ((W.quotient _ hr).comp_hasFDerivAt x.val ((hs x).differentiableAt (by simp)).hasFDerivAt).fderiv,
    smul_apply,smul_eq_mul,Function.comp_apply,ratio]
  field_simp
  ring

theorem strict_inner (hz : z ∈ rootDomain n) {k : Ambient n}
    (hk : k ≠ 0) (ht : ⟪z.1.1,k⟫ = 0) : 0 < ⟪k,z.1.2.2 k⟫ := by
  have hp := norm_pos_iff.mpr hk
  let y : Directions n := ⟨‖k‖⁻¹ • k,by simp [norm_smul,hp.ne']⟩
  have h := hz.2.2 y (by change ⟪_,‖k‖⁻¹ • k⟫ = 0; rw [real_inner_smul_right,ht,mul_zero])
  change 0 < ⟪‖k‖⁻¹ • k,z.1.2.2 (‖k‖⁻¹ • k)⟫ at h
  rw [map_smul,real_inner_smul_right,real_inner_smul_left] at h
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h (inv_pos.mpr hp).le) (inv_pos.mpr hp).le

theorem ratio_strict (W : Projective m w d J) (hs : Newton.Smooth u)
    (hz : data u x.val ∈ admissible m w d J n) : StrictJet (data (ratio w d ∘ u) x.val) := by
  let z := data u x.val
  let v := tilt m w z
  have hp := W.pos _ hz.1.2.1
  have hv := tilt_pos W.toWarping hz.1
  have he := tilt_sq W.toWarping hz.1
  rw [tangential_data] at he
  refine ⟨div_pos hp.2 hp.1,fun k hk => ?_⟩
  have kt : k.val ∈ Tangent x := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hk
  let L := unfactor m.σ (w z.1.2.1) v z.2
  have hl : L k.val ∈ Tangent x := unfactor_tangent _ _ _ (slope_mem _ _) kt
  have hn : L k.val ≠ 0 := by
    intro e
    have eq := unfactor_injective hp.1 hv he (e.trans (map_zero L).symm)
    exact (norm_ne_zero_iff.mp (by rw [unit_norm k]; exact one_ne_zero)) eq
  have hh := strict_inner hz.2 hn (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hl)
  have heq : shape m w d z = shapeJet m.σ (w z.1.2.1) (d z.1.2.1) v z := by
    unfold shape
    rw [show tangential z = z.2 from tangential_data u x,Prod.mk.eta]
  change 0 < ⟪L k.val,(shape m w d z).1.2.2 (L k.val)⟫ at hh
  rw [heq] at hh
  simp only [shapeJet,shapeMap_inner] at hh
  have ei : factor m.σ (w z.1.2.1) v z.2 (L k.val) = k.val :=
    factor_unfactor hp.1 hv he _
  rw [ei] at hh
  rw [data,ratio_form W hs (x:=x) hz.1.2.1 hv _ kt _ kt]
  exact mul_pos (div_pos hv (sq_pos_of_pos hp.1)) hh

theorem ratio_support_bound (W : Projective m w d J) (hs : Newton.Smooth u)
    (hz : ∀ x : Directions n, data u x.val ∈ admissible m w d J n)
    {M : ℝ} (hb : ∀ x : Directions n, ratio w d (u x.val) ≤ M) (x : Directions n) :
    ratio w d (u x.val) ^ 2 + ⟪(data u x.val).2,(data u x.val).2⟫ / w (u x.val)^4 ≤ M^2 := by
  have hh : Newton.Smooth (ratio w d ∘ u) :=
    fun x => (W.smooth_ratio (hz x).1.2.1).comp x.val (hs x)
  obtain ⟨B,hB,hp⟩ := support_model hh (fun y => ratio_strict W hs (hz y))
  have hM : ‖B.gauss x.val‖ ≤ M := (position_range hp (by rw [hB]; exact hb) x).2
  have hh' := pow_le_pow_left₀ (norm_nonneg _) hM 2
  rw [← real_inner_self_eq_norm_sq,← data_position,hB,position_data] at hh'
  have he : ⟪x.val,(data u x.val).2⟫ = 0 := by rw [Quadric.gradient_of_data,grad_normal]
  have hc : ⟪(data u x.val).2,x.val⟫ = 0 := by rw [real_inner_comm,he]
  have hσ : m.σ ^ 2 = 1 := by cases m <;> norm_num [CurvedLaw.σ]
  simp only [ratio_gradient W hs (hz x).1.2.1,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,he,hc,
    Function.comp_apply] at hh'
  rw [real_inner_self_eq_norm_sq x.val,unit_norm] at hh'
  apply le_trans _ hh'
  apply le_of_eq
  ring_nf
  rw [hσ]
  ring

end ParabolicCurvature.Analysis.Polar
