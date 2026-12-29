import ParabolicCurvature.ParabolicFlow
import ChristoffelMinkowski.RadiusContinuity

/-! # Joint continuity of the ordered principal radii

At a fixed normal the two support Hessians act on the same tangent
space. Their difference bounds the change of each ordered radius.
We combine this estimate with spatial continuity at the reference time.
-/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis

open LabelFlow Continuation

variable {n : ℕ} {u : ℝ → Ambient n → ℝ} {T : ℝ}
    {G : Point n → ℝ} {Ω : Set (Point n)}

private def radiusForm (s : Ambient n → ℝ) (x v : Directions n) :=
  ⟪v.val,(data s x.val).1.2.2 v.val⟫

private theorem radiusForm_eq (s : Ambient n → ℝ) (x v : Directions n)
    (ho : ⟪x.val,v.val⟫ = 0) : radiusForm s x v = WeakLimit.radius s x v.val := by
  rw [radiusForm,data,Short.state_form _ _ _ _ ho ho]
  rw [Newton.form,WeakLimit.radius,real_inner_self_eq_norm_sq,
    show ‖v.val‖ = 1 by simp,one_pow]
  ring

private theorem ordered_compare (A B : WeakLimit.Support (Ambient n) n)
    (ha : A.Strict) (hb : B.Strict) (x : Directions n) {ε : ℝ}
    (h : ∀ v, radiusForm A.s x v ≤ radiusForm B.s x v + ε) (i : Fin n) :
    A.radii x i ≤ B.radii x i + ε := by
  have ra : PrincipalRadii (fun u => A.s u.val) x (A.radii x) := ⟨ha x,A.principal x⟩
  have rb : PrincipalRadii (fun u => B.s u.val) x (B.radii x) := ⟨hb x,B.principal x⟩
  obtain ⟨e,he⟩ := ra.2
  obtain ⟨f,hf⟩ := rb.2
  apply compare_diagonal e f (A.ordered x) (B.ordered x) _ i
  intro w hw
  let v : Directions n := ⟨w.val,by rw [mem_sphere,dist_zero_right]; exact hw⟩
  have ho : ⟪x.val,v.val⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.prop
  have hv := h v
  rw [radiusForm_eq _ x v ho,radiusForm_eq _ x v ho,
    radius_unique (WeakLimit.hasRadius_ambient x v ho (A.smooth x)) (he v ho),
    radius_unique (WeakLimit.hasRadius_ambient x v ho (B.smooth x)) (hf v ho)] at hv
  exact hv

private theorem form_continuous (H : Flow G Ω (Icc 0 T) u) :
    Continuous (fun p : Icc (0:ℝ) T × Directions n × Directions n =>
      radiusForm (u p.1) p.2.1 p.2.2) := by
  have hd : Continuous (fun p : Icc (0:ℝ) T × Directions n × Directions n =>
      data (u p.1) p.2.1.val) :=
    (mixed_data H.base).joint.continuousOn.comp_continuous
      ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_subtypeVal.comp continuous_snd.fst)) (fun p => ⟨p.1.prop,offZero_dir p.2.1⟩)
  have hv : Continuous (fun p : Icc (0:ℝ) T × Directions n × Directions n => p.2.2.val) :=
    continuous_subtypeVal.comp continuous_snd.snd
  exact hv.inner (hd.fst.snd.snd.clm_apply hv)

set_option maxHeartbeats 650000 in
theorem radii_continuous (H : Flow G Ω (Icc 0 T) u)
    (B : Icc (0:ℝ) T → WeakLimit.Support (Ambient n) n)
    (he : ∀ t, (B t).s = u t) (hs : ∀ t, (B t).Strict) :
    Continuous (fun x : Icc (0:ℝ) T × Directions n => (B x.1).radii x.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_pi_nhds.mpr
  intro i
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hh := half_pos hε
  have hu : ∀ᶠ t : Icc (0:ℝ) T in 𝓝 p.1, ∀ v ∈ (univ : Set (Directions n × Directions n)),
      dist (radiusForm (u t) v.1 v.2) (radiusForm (u p.1) v.1 v.2) < ε / 2 := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro v _
    have hv := form_continuous H
    have hc : Continuous (fun z : Icc (0:ℝ) T × Directions n × Directions n =>
        radiusForm (u p.1) z.2.1 z.2.2) :=
      hv.comp (f:=fun z : Icc (0:ℝ) T × Directions n × Directions n => (p.1,z.2))
        (continuous_const.prodMk continuous_snd)
    exact ((hv.continuousAt (x:=(p.1,v))).tendsto.dist hc.continuousAt.tendsto).eventually
      (gt_mem_nhds (by simpa only [dist_self] using hh : dist _ _ < ε / 2))
  have hg : Continuous (fun x : Icc (0:ℝ) T × Directions n => (B p.1).radii x.2 i) :=
    (continuous_apply i).comp ((B p.1).continuous_radii.comp continuous_snd)
  filter_upwards [(continuous_fst.tendsto p).eventually hu,
    Metric.tendsto_nhds.mp (hg.tendsto p) _ hh] with z hz hz'
  have hv (v : Directions n) :
      |radiusForm (B z.1).s z.2 v - radiusForm (B p.1).s z.2 v| < ε/2 := by
    rw [← Real.dist_eq,he,he]
    exact hz (z.2,v) trivial
  have h₁ := ordered_compare (B z.1) (B p.1) (hs _) (hs _) z.2
    (fun v => sub_le_iff_le_add'.mp (abs_lt.mp (hv v)).2.le) i
  have h₂ := ordered_compare (B p.1) (B z.1) (hs _) (hs _) z.2 (ε:=ε/2)
    (fun v => sub_le_iff_le_add'.mp (by rw [← neg_sub]; exact neg_le.mpr (abs_lt.mp (hv v)).1.le)) i
  apply lt_of_le_of_lt (dist_triangle _ ((B p.1).radii z.2 i) _)
  rw [Real.dist_eq]
  have h₃ : |(B z.1).radii z.2 i - (B p.1).radii z.2 i| ≤ ε/2 :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  exact (add_lt_add_of_le_of_lt h₃ hz').trans_eq (add_halves ε)

end ParabolicCurvature.Analysis
