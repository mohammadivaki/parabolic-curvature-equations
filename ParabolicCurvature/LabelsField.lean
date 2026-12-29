module

public import ParabolicCurvature.LabelsExtension

/-! # Cancellation of the tangential velocity in Gauss coordinates

These are the differential identities of ChristoffelMinkowski.LabelFlowField
for an arbitrary strictly convex path of support functions. -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis

open LabelFlow Continuation Space

variable {n : ℕ} {F : Point n → ℝ} {Ω : Set (Point n)} {s u : ℝ → Ambient n → ℝ}
    {I : Set ℝ} {T t : ℝ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

open InnerProductSpace

structure SupportPath (I : Set ℝ) (s : ℝ → Ambient n → ℝ) : Prop where
  smooth : SmoothAlong s I
  model : ∀ {t}, t ∈ I → ∃ B : WeakLimit.Support (Ambient n) n, B.s = s t ∧ B.Strict

theorem SupportPath.smooth_G (h : SupportPath I s) (ht : t ∈ I)
    (u : Directions n) : ContDiffAt ℝ ∞ (G s).uncurry (t,u.val) := by
  let L := (toDual ℝ (Ambient n)).symm.toContinuousLinearEquiv
  have hd := smooth_dx (h.smooth t ht u)
  exact ((h.smooth t ht u).smul contDiffAt_snd).add
    ((L.contDiff.contDiffAt.comp _ hd).sub ((hd.clm_apply contDiffAt_snd).smul contDiffAt_snd))

theorem SupportPath.dt_inner (h : SupportPath I s) (ht : t ∈ I)
    (u : Directions n) :
    ⟪u.val,dt (G s) t u.val⟫ = dt s t u.val := by
  have hd := (has_dt ((h.smooth_G ht u).differentiableAt (by simp))).inner ℝ
    (hasDerivAt_const _ u.val)
  simp only [gauss_inner, inner_zero_right, zero_add] at hd
  rw [real_inner_comm]
  exact hd.unique (has_dt ((h.smooth t ht u).differentiableAt (by simp)))

theorem SupportPath.smooth_L (h : SupportPath I s) (ht : t ∈ I)
    (u : Directions n) : ContDiffAt ℝ ∞ (L s).uncurry (t,u.val) := by
  have hr := (smooth_radial n).contDiffAt.comp (f := Prod.snd) (t,u.val) contDiffAt_snd
  exact ((smooth_dx (h.smooth_G ht u)).clm_comp (contDiffAt_const.sub hr)).add hr

theorem SupportPath.L_inner (h : SupportPath I s) (ht : t ∈ I)
    (u : Directions n) (v : Ambient n) :
    ⟪u.val,L s t u.val v⟫ = ⟪u.val,v⟫ := by
  obtain ⟨B,he,_⟩ := h.model ht
  let w : Tangent u := ⟨Newton.project u.val v,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (Newton.project_normal (norm_eq_of_mem_sphere u) _)⟩
  have hw := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (B.derivative_tangent u w)
  rw [L_apply, dx, gauss_eq he, inner_add_right, hw, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one, zero_add]

theorem SupportPath.L_invertible (h : SupportPath I s) (ht : t ∈ I)
    (u : Directions n) : (L s t u.val).IsInvertible := by
  obtain ⟨B,he,hB⟩ := h.model ht
  have hker (v : Ambient n) (hv : L s t u.val v = 0) : v = 0 := by
    have hn : ⟪u.val,v⟫ = 0 := by rw [← h.L_inner ht u v, hv, inner_zero_right]
    rw [L_apply, Newton.project, hn, zero_smul, sub_zero, add_zero, dx, gauss_eq he] at hv
    let w : Tangent u := ⟨v,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hn⟩
    have hw : B.dGauss u w = 0 := Subtype.ext hv
    exact congrArg Subtype.val ((B.dGauss_bijective hB u).1 (hw.trans (map_zero _).symm))
  let A := (L s t u.val).toLinearMap
  have hi : Function.Injective A := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hker)
  exact ⟨(LinearEquiv.ofBijective A ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
    ).toContinuousLinearEquiv, rfl⟩

theorem SupportPath.field_smooth (h : SupportPath I s) (ht : t ∈ I)
    (u : Directions n) : ContDiffAt ℝ ∞ (field s).uncurry (t,u.val) := by
  have hv := ((h.L_invertible ht u).contDiffAt_map_inverse.comp (t,u.val)
    (h.smooth_L ht u)).clm_apply (smooth_dt (h.smooth_G ht u))
  exact ((contDiffAt_snd.inner ℝ hv).smul contDiffAt_snd).sub
    ((contDiffAt_snd.inner ℝ contDiffAt_snd).smul hv)

theorem SupportPath.cancel (h : SupportPath I s) (ht : t ∈ I)
    (u : Directions n) :
    dt (G s) t u.val + dx (G s) t u.val (field s t u.val) = dt s t u.val • u.val := by
  let v := (L s t u.val).inverse (dt (G s) t u.val)
  have he : L s t u.val v = dt (G s) t u.val :=
    (h.L_invertible ht u).self_apply_inverse _
  have hn : ⟪u.val,v⟫ = dt s t u.val := by
    rw [← h.L_inner ht u v, he, h.dt_inner ht u]
  have hf : field s t u.val = - Newton.project u.val v := by
    change ⟪u.val,v⟫ • u.val - ⟪u.val,u.val⟫ • v = _
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, one_smul,
      Newton.project, neg_sub]
  rw [← he, L_apply, hf, map_neg, hn, add_right_comm, add_neg_cancel, zero_add]

theorem SupportPath.along (h : SupportPath I s) (ht : t ∈ I)
    {u : Directions n} {γ : ℝ → Ambient n} (he : γ t = u.val)
    (hd : HasDerivAt γ (field s t u.val) t) :
    HasDerivAt (fun r => G s r (γ r)) (dt s t u.val • u.val) t := by
  have hg := (h.smooth_G ht u).differentiableAt (by simp)
  have hf : HasFDerivAt (G s).uncurry (fderiv ℝ (G s).uncurry (t,u.val)) (t,γ t) := by
    rw [he]
    exact hg.hasFDerivAt
  have hγ := hf.comp_hasDerivAt (f := fun r => (r,γ r)) t (HasDerivAt.prodMk (hasDerivAt_id' t) hd)
  apply hγ.congr_deriv
  rw [← h.cancel ht u, has_dx hg, dt, ← map_add]
  simp

end ParabolicCurvature.Analysis
