import ParabolicCurvature.LabelsField
import ParabolicCurvature.Monotone
import ChristoffelMinkowski.RadialEvolution

/-! # The radial function along the Euclidean motion, Section 5.1 -/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis
open LabelFlow Continuation Space

variable {n : ℕ} {a b T t : ℝ} {F : (Fin n → ℝ) → ℝ} {f : PrescribedData n}
    {G : Point n → ℝ} {Ω : Set (Point n)} {x : Directions n}
    {L : Law} {u : ℝ → Ambient n → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

namespace Ray

abbrev Body (n : ℕ) := WeakLimit.Support (Ambient n) n

variable (B : ℝ → Body n)

def slices (t : ℝ) : Slice n where
  X := (B t).embedding
  D := fun v => dt (fun r => (B r).gauss) t v.val
  ν := id
  κ := fun v i => ((B t).radii v i)⁻¹
  p := 0

def ρ (t : ℝ) (y : Directions n) := Radial.radius (slices B) 0 t y.val
def normal (t : ℝ) (y : Directions n) := Radial.label (slices B) 0 t y

theorem interior_zero (C : Body n) (hC : C.Strict) :
    (0 : Ambient n) ∈ interior (Approximation.body (Embedding.support C.embedding)) := by
  rw [funext (C.embedding_support hC)]
  apply (Approximation.mem_interior_iff (Newton.Smooth.cont C.smooth)).mpr
  exact fun v => by simpa [Homotopy.gap] using C.positive v

theorem bijective (C : Body n) (hC : C.Strict) :
    Function.Bijective (fun z => directionOf (C.embedding z - 0)) :=
  radial_bijective (C.embedding_outward hC) (C.embedding_injective hC)
    (C.embedding_density hC n) (interior_zero C hC)

theorem immersed (C : Body n) (hC : C.Strict) : Immersed C.embedding := by
  refine ⟨C.gauss,fun z => ⟨rfl,C.gauss_smooth z,?_⟩⟩
  intro v hv w hw he
  have hh : C.dGauss z ⟨v,hv⟩ = C.dGauss z ⟨w,hw⟩ := Subtype.ext he
  exact congrArg Subtype.val ((C.dGauss_bijective hC z).1 hh)

variable (he : ∀ t, 0 ≤ t → (B t).s = u t) (hs : ∀ t, (B t).Strict)
    (H : Global G Ω u) (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ G Ω)

include he hs H ho hg

theorem regular (ht : 0 < t) : Radial.Regular (slices B) 0 t := by
  have h : SupportPath (Ioi 0) u := by
    refine ⟨fun r hr v => ?_,fun {r} hr => ⟨B r,he _ hr.le,hs r⟩⟩
    have hr' : 0 < r+1 := add_pos (show 0 < r from hr) one_pos
    exact (((H _ hr').joint_smooth hr' ho hg r ⟨hr.le,(lt_add_one _).le⟩ v).contDiffAt
      (prod_mem_nhds (Icc_mem_nhds hr (lt_add_one _)) univ_mem))
  refine ⟨⟨LabelFlow.G u,?_,h.smooth_G ht⟩,immersed _ (hs _),
    (B t).embedding_outward (hs _),interior_zero _ (hs _),bijective _ (hs _)⟩
  filter_upwards [lt_mem_nhds ht] with r hr
  intro v
  rw [LabelFlow.gauss_eq (he r hr.le)]
  rfl

theorem radius_eq (ht : 0 < t) (y : Directions n) :
    (B t).gauss (normal B t y).val = ρ B t y • y.val := by
  have hh := (regular B he hs H ho hg ht).radial y
  rw [zero_add] at hh
  exact hh

theorem angle_pos (ht : 0 < t) (y : Directions n) : 0 < ⟪y.val,(normal B t y).val⟫ :=
  (regular B he hs H ho hg ht).angle y

def speed (G : Point n → ℝ) (u : ℝ → Ambient n → ℝ) (y : Directions n) (r : ℝ) :=
  G (data (u r) (normal B r y).val) * ⟪y.val,(normal B r y).val⟫⁻¹

theorem radial_time (ht : 0 < t) (y : Directions n) :
    HasDerivAt (fun r => ρ B r y) (speed B G u y t) t := by
  have := directions_nonempty n
  let z := normal B t y
  let r := fun s => ρ B s y
  have hh := (regular B he hs H ho hg ht).smooth_radius y
  have hr : HasDerivAt r (deriv r t) t :=
    ((hh.1.comp (f:=fun s => (s,y.val)) t (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
      (by simp)).hasDerivAt
  have h : IsLocalMax (fun s => ⟪r s • y.val,z.val⟫ - u s z.val) t := by
    filter_upwards [lt_mem_nhds ht] with s hst
    change ⟪ρ B s y • y.val,z.val⟫ - u s z.val ≤ ⟪ρ B t y • y.val,z.val⟫ - u t z.val
    rw [← radius_eq B he hs H ho hg ht,← radius_eq B he hs H ho hg hst,
      ← LabelFlow.gauss_eq (he t ht.le),LabelFlow.gauss_inner,sub_self]
    apply sub_nonpos.mpr
    rw [← he s hst.le,← (B s).embedding_support (hs s)]
    exact (Embedding.support_max (B s).embedding z).2 (mem_range_self (normal B s y))
  have hd := h.hasDerivAt_eq_zero (((hr.smul_const y.val).inner ℝ
    (hasDerivAt_const _ z.val)).sub (H.derivative z t ht))
  simp only [inner_zero_right,zero_add,real_inner_smul_left,sub_eq_zero] at hd
  refine hr.congr_deriv ?_
  unfold speed
  rw [← hd,mul_inv_cancel_right₀ (angle_pos B he hs H ho hg ht y).ne']

theorem radius_bounds (E : ExtendedSpeed L F f G Ω) (hF : Assumption31i F)
    (A : Barriers f a b) (hu : u 0 = fun _ => a) (ht : 0 < t) (y : Directions n) :
    a ≤ ρ B t y ∧ ρ B t y ≤ u t y.val ∧ u t y.val ≤ b := by
  have := directions_nonempty n
  let z := normal B t y
  have h (v : Directions n) := (height_bounds E hF A (H (t+1) (by positivity)) hu
    ⟨ht.le,(lt_add_one _).le⟩ v).1
  have hr := radius_eq B he hs H ho hg ht y
  rw [← LabelFlow.gauss_eq (he t ht.le)] at hr
  refine ⟨(h z).1.trans ?_,?_,(h y).2⟩
  · rw [← LabelFlow.gauss_inner u t z,hr,real_inner_smul_left]
    have hc : ⟪y.val,z.val⟫ ≤ 1 := by simpa using real_inner_le_norm y.val z.val
    exact mul_le_of_le_one_right ((regular B he hs H ho hg ht).positive y).le hc
  · have hh := (Embedding.support_max (B t).embedding y).2 (mem_range_self z)
    rw [(B t).embedding_support (hs t),he t ht.le] at hh
    change ⟪(B t).gauss z.val,y.val⟫ ≤ _ at hh
    rw [← LabelFlow.gauss_eq (he t ht.le),hr,real_inner_smul_left,
      real_inner_self_eq_norm_sq,unit_norm,one_pow,mul_one] at hh
    exact hh

omit hs H ho hg in
theorem radius_initial (hu : u 0 = fun _ => a) (ha : 0 < a) (y : Directions n) :
    ρ B 0 y = a := by
  let z := normal B 0 y
  have h : (B 0).gauss z.val = a • z.val := by
    rw [← LabelFlow.gauss_eq (he 0 le_rfl)]
    simp [LabelFlow.G,LabelFlow.inverseGauss,hu]
  rw [ρ,Radial.radius,direction_unit,sub_zero]
  change ‖(B 0).gauss z.val‖ = a
  rw [h,norm_smul,unit_norm,mul_one,Real.norm_eq_abs,abs_of_pos ha]

theorem radius_integral (E : ExtendedSpeed L F f G Ω) (hF : Assumption31i F)
    (A : Barriers f a b) (hu : u 0 = fun _ => a) (D : MotionControl G Ω a) (y : Directions n) :
    ∃ r : ℝ, Tendsto (fun t => ρ B t y) atTop (𝓝 r) ∧
      IntegrableOn (speed B G u y) (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), speed B G u y t) = r - a := by
  have hr (t : ℝ) (ht : 0 < t) := radius_bounds B he hs H ho hg E hF A hu ht y
  have hd (t : ℝ) (ht : 0 < t) := radial_time B he hs H ho hg ht y
  have hn (t : ℝ) (ht : 0 < t) : 0 ≤ speed B G u y t := by
    have hh := (flow_sign D (H (t+1) (by positivity)) hu (by positivity)
      (normal B t y)).2 _ ⟨ht.le,(lt_add_one _).le⟩
    exact mul_nonneg hh (inv_pos.mpr (angle_pos B he hs H ho hg ht y)).le
  have hi := radius_initial B he hu A.inner y
  have hc : ContinuousWithinAt (fun t => ρ B t y) (Ici 0) 0 := by
    have hz : ContinuousWithinAt (fun t => u t y.val) (Ici 0) 0 :=
      ((H 1 one_pos).eqn 0 ⟨le_rfl,zero_le_one⟩ y).2.continuousWithinAt.mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE one_pos)
    unfold ContinuousWithinAt at hz ⊢
    simp only [hu] at hz
    simp only [hi]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rcases (show 0 ≤ t from ht).eq_or_lt with h|h
      · subst t; exact hi.ge
      · exact (hr t h).1
    filter_upwards [self_mem_nhdsWithin] with t ht
    rcases (show 0 ≤ t from ht).eq_or_lt with h|h
    · subst t
      simp only [hi,hu,le_refl]
    exact (hr t h).2.1
  obtain ⟨c,hc'⟩ := energy_has_limit (f:=fun t => -ρ B t y) (d:=fun t => -speed B G u y t)
    (fun t ht => (hd t ht).neg) (fun t ht => neg_nonpos.mpr (hn t ht)) ⟨-b,by
      rintro _ ⟨t,ht,rfl⟩
      exact neg_le_neg ((hr t ht).2.1.trans (hr t ht).2.2)⟩
  have ht : Tendsto (fun t => ρ B t y) atTop (𝓝 (-c)) := by simpa only [neg_neg] using hc'.neg
  have hint := integrableOn_Ioi_deriv_of_nonneg hc hd hn ht
  exact ⟨_,ht,hint,by rw [integral_Ioi_of_hasDerivAt_of_tendsto hc hd hint ht,hi]⟩

end Ray
end ParabolicCurvature.Analysis
