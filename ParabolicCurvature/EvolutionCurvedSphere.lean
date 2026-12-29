import ParabolicCurvature.EvolutionCurvedEstimate
import ChristoffelMinkowski.RadiusLimit

/-! # The estimates on a spherical annulus

The hypothesis on the spatial Hessian is applied on the great circle
through the point in the prescribed unit direction. -/
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Evolution

open RoundSphere

variable {n : ℕ} {a b C ε : ℝ} {F : (Fin n → ℝ) → ℝ}

open Real

variable {f : SphericalDatum n}

theorem slice_hessian {g : SphericalDatum n} {p : Args (Ambient (n+1))}
    (h : ContDiffAt ℝ ∞ g p) (v : Ambient (n+1)) :
    fderiv ℝ (fderiv ℝ g) p (0,v,0) (0,v,0) =
      fderiv ℝ (fderiv ℝ (fun x => g (p.1,x,p.2.2))) p.2.1 v v := by
  have he : ContDiffAt ℝ ∞ (fun x => g (p.1,x,p.2.2)) p.2.1 :=
    h.comp (f:=fun x => (p.1,x,p.2.2)) _ (by fun_prop)
  rw [← second_line_zero _ h,← second_line_zero _ he]
  have hv : (fun t : ℝ => g (p + t • (0,v,0))) =
      fun t => g (p.1,p.2.1 + t • v,p.2.2) := by
    funext t
    congr 1
    ext <;> simp
  rw [hv]

namespace SphericalMotion

def region (h : SphericalData F f a b) : Zone n where
  K := 1
  sign := Or.inl rfl
  region := annulus n a b
  compact := by
    have hc : Continuous (fun x : Ambient (n+1) => ⟪(pole n).val,x⟫) := by fun_prop
    simpa only [annulus,Metric.sphere,dist_zero_right,inter_def,mem_ofPred,mem_preimage] using
      (isCompact_sphere (0 : Ambient (n+1)) 1).inter_right
        (isClosed_Icc (a:=cos b) (b:=cos a) |>.preimage hc)
  m := sin a
  H := sin b
  l := cos b
  L := cos a
  positive := (warping_pos h.inner (h.order.trans h.outer)).1
  outer := (warping_pos (h.inner.trans h.order) h.outer).1
  north := (warping_pos (h.inner.trans h.order) h.outer).2
  top := (warping_pos h.inner (h.order.trans h.outer)).2
  base := by
    intro x hx
    simp [quad,hx.1]
  height := fun _ hx => hx.2
  radial := by
    intro x hx
    have hb := (warping_pos (h.inner.trans h.order) h.outer).2.le
    have hl := pow_le_pow_left₀ hb hx.2.1 2
    have hu := pow_le_pow_left₀ (hb.trans hx.2.1) hx.2.2 2
    unfold axial
    constructor <;> linarith only [hl,hu,sin_sq_add_cos_sq a,sin_sq_add_cos_sq b]

def prescribed (f : SphericalDatum n) (p : Args (Ambient (n+1))) :=
  -(f (p.1,angle p.2.1,angle p.2.2))⁻¹

variable (h : SphericalData F f a b)

theorem prescribed_eq (s : ℝ) (x v : Directions (n+1)) :
    prescribed f (s,x.val,v.val) = -(f (s,x.val,v.val))⁻¹ := by
  simp [prescribed,angle]

theorem unit {v : Ambient (n+1)} (hv : v ∈ (region h).unit) : ‖v‖ = 1 := by
  have he : quad 1 v v = 1 := hv.1
  simp only [quad,sub_self,zero_mul,add_zero,real_inner_self_eq_norm_sq] at he
  nlinarith only [he,norm_nonneg v]

theorem regular {p : Args (Ambient (n+1))} (hp : p ∈ (region h).arguments) :
    ContDiffAt ℝ ∞ (prescribed f) p ∧ prescribed f p < 0 := by
  have hs : 0 < p.1 := (region h).positive.trans_le hp.1.1
  have hx : p.2.1 ∈ annulus n a b := hp.2.1
  let v : Directions (n+1) := ⟨p.2.2,by simpa using unit h hp.2.2⟩
  have he : (p.1,angle p.2.1,angle p.2.2) = p := by
    simp [angle,hx.1,unit h hp.2.2]
  have hd : ContDiffAt ℝ ∞ f (p.1,angle p.2.1,angle p.2.2) := by
    rw [he]; exact h.smooth _ hs _ hx v
  have hpos : 0 < f (p.1,angle p.2.1,angle p.2.2) := by
    rw [he]; exact h.positive _ hs _ hx v
  have hx' := angle_smooth (norm_ne_zero_iff.mp (hx.1.trans_ne one_ne_zero))
  have hv' := angle_smooth (norm_ne_zero_iff.mp ((unit h hp.2.2).trans_ne one_ne_zero))
  refine ⟨?_,neg_neg_of_pos (inv_pos.mpr hpos)⟩
  have hcomp : ContDiffAt ℝ ∞ (fun q : Args (Ambient (n+1)) => f (q.1,angle q.2.1,angle q.2.2)) p :=
    hd.comp (f:=fun q => (q.1,angle q.2.1,angle q.2.2)) p
    (contDiffAt_fst.prodMk ((hx'.comp p (contDiffAt_fst.comp p contDiffAt_snd)).prodMk
      (hv'.comp p (contDiffAt_snd.comp p contDiffAt_snd))))
  exact (hcomp.inv hpos.ne').neg

theorem hessian (p : Zone.Evaluation n) (hp : p ∈ (region h).evaluations) :
    (region h).spatial (prescribed f) p < 0 := by
  have ha : p.1.2.1 ∈ annulus n a b := hp.1.2.1
  let x : Directions (n+1) := ⟨p.1.2.1,by simpa using ha.1⟩
  let v : Directions (n+1) := ⟨p.2,by simpa using unit h hp.2.1⟩
  let ν : Directions (n+1) := ⟨p.1.2.2,by simpa using unit h hp.1.2.2⟩
  let g (y : Ambient (n+1)) := prescribed f (p.1.1,y,ν.val)
  have ho : ⟪x.val,v.val⟫ = 0 := by
    have he : quad 1 p.2 p.1.2.1 = 0 := hp.2.2
    rw [real_inner_comm]
    simpa [quad] using he
  have hc := (regular h hp.1).1
  have hd : ContDiffAt ℝ ∞ g x.val :=
    hc.comp (f:=fun y => (p.1.1,y,ν.val)) _ (by fun_prop)
  have hz : fderiv ℝ g x.val x.val = 0 := by
    have hu := (hasDerivAt_id' (1:ℝ)).smul_const x.val
    rw [one_smul] at hu
    have ht := (diff hd).hasFDerivAt.comp_hasDerivAt_of_eq 1 hu (one_smul _ _).symm
    apply ht.unique ((hasDerivAt_const _ (g x.val)).congr_of_eventuallyEq _)
    filter_upwards [eventually_gt_nhds one_pos] with t ht'
    simp only [Function.comp_apply,g,prescribed,angle_smul x ht']
    simp [angle]
  obtain ⟨d,hneg,hh⟩ := h.hessian _ ((region h).positive.trans_le hp.1.1.1) x ha ν v ho
  have he := WeakLimit.hasRadius_ambient x v ho hd
  have hu : (fun y : Directions (n+1) => g y.val) =
      fun y => -(f (p.1.1,y.val,ν.val))⁻¹ := funext fun y => prescribed_eq _ y ν
  rw [hu] at he
  rw [ChristoffelMinkowski.Spherical.radius_unique hh he,WeakLimit.radius,hz,sub_zero] at hneg
  rw [Zone.spatial,slice_hessian hc,show (region h).K = 1 from rfl,one_mul,add_comm]
  exact hneg

theorem data : (region h).Data (prescribed f) :=
  ⟨fun _ hp => (regular h hp).1,fun _ hp => (regular h hp).2,hessian h⟩

def initial (h₁ : Assumption31i F) : InnerSlice F (region h) (prescribed f) where
  point := RoundSphere.point a
  normal := RoundSphere.normal a
  curvature := cos a / sin a
  positive := div_pos (region h).top (region h).positive
  radial := fun _ => RoundSphere.radial_eq _ _
  lower := by
    intro u
    let x : Directions (n+1) := ⟨point a u.val,by simp [point_unit]⟩
    let v : Directions (n+1) := ⟨normal a u.val,by simp [normal_unit]⟩
    rw [prescribed_eq (x:=x) (v:=v),neg_le_neg_iff]
    apply inv_anti₀
      (h₁.positive _ (fun _ => div_pos (region h).top (region h).positive))
    have he := h.lower u
    dsimp only at he
    rw [geodesicSphere_support] at he
    exact he

end SphericalMotion

open SphericalMotion

theorem Slab.round_estimate_3_2_sphere (h₁ : Assumption31i F) (h₃ : Assumption31iii F)
    (hp : SphericalData F f a b) :
    ∃ ℓ L : ℝ, 0 < ℓ ∧ 0 < L ∧
      ∀ {W D : Type} [TopologicalSpace W] [CompactSpace W]
      [NormedAddCommGroup D] [NormedSpace ℝ D] (T : Slab W D (Ambient (n+1)) F),
      T.Curved (region hp) (prescribed f) → Slab.Timed T → T.Starts (SphericalMotion.initial hp h₁) →
      ∀ x i, ℓ ≤ T.κ x i ∧ T.κ x i ≤ L :=
  Slab.round_estimate_3_2_curved h₁ h₃.toAssumption31ii (fun _ => h₃)
    (data hp) (SphericalMotion.initial hp h₁)

end ParabolicCurvature.Evolution
