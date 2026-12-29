module

public import ParabolicCurvature.Analysis.Response
public import ChristoffelMinkowski.ShortSmoothOrbit

/-! # The spatial rotations of the initial fields -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime

namespace ParabolicCurvature.Analysis

variable {α : ℝ≥0} {T : ℝ} {n : ℕ} {l M : ℝ} {hT : 0 < T}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite


def twist (Q : Rotation n) : Jets n α T →L[ℝ] Jets n α T :=
  HolderSpace.compLipschitzL _ (rotateSlab_lip Q)

theorem twist_apply (Q : Rotation n) (Y : Jets n α T) (p) :
    twist Q Y p = Y (rotateSlab Q p) := by
  rw [twist,HolderSpace.compLipschitzL_apply]

theorem twist_at (Q : Rotation n) (Y : Jets n α T) (x : Directions n) (t : Icc (0:ℝ) T) :
    twist Q Y (slabMk x t) = Y (slabMk (rotatePoint Q x) t) := by
  rw [twist_apply,rotateSlab,space_slabMk,slabTime_slabMk]

theorem twist_norm (Q : Rotation n) (Y : Jets n α T) : ‖twist Q Y‖ ≤ ‖Y‖ :=
  ((HolderSpace.compLipschitzL _ (rotateSlab_lip Q)).le_of_opNorm_le
    (HolderSpace.norm_compLipschitzL_le_one _) Y).trans_eq (one_mul _)

@[simp] theorem twist_one (Y : Jets n α T) : twist 1 Y = Y := by
  ext1 p
  have h : rotateSlab 1 p = p := slabMk_space_slabTime p
  rw [twist_apply,h]

def action (Q : Rotation n) := (conjugate Q).prodMap (matrixOf Q.symm)

def transport (Q : Rotation n) : Jets n α T →L[ℝ] Jets n α T :=
  composeField (action Q)

theorem action_delta (Q : Rotation n) (f : Ambient n → ℝ) (x : Ambient n) :
    action Q (delta f (Q x)) = delta (f ∘ Q) x := by
  apply Prod.ext (conjugate_variation Q f x)
  change Q.symm (slope f (Q x)) = slope (f ∘ Q) x
  apply ext_inner_left ℝ
  intro b
  rw [← Q.inner_map_map b (Q.symm _),Q.apply_symm_apply]
  unfold slope
  rw [projected_inner,projected_inner,raiseL_apply,raiseL_apply,
    Newton.raise_inner,Newton.raise_inner]
  change _ = fderiv ℝ (f ∘ Q.toContinuousLinearEquiv) x _
  rw [ContinuousLinearEquiv.comp_right_fderiv]
  change _ = fderiv ℝ f (Q x) (Q (projection x b))
  rw [projection_apply,projection_apply,Newton.project,Newton.project,Q.inner_map_map]
  simp only [map_sub,map_smul]

@[simp] theorem transport_one :
    transport (α:=α) (T:=T) (1 : Rotation n) = ContinuousLinearMap.id ℝ _ := by
  ext1 Y
  ext1 p
  rw [transport,composeField_apply]
  rfl

variable {x : Ambient n} {Q : Ambient n → Rotation n}
    {s : Ambient n → ℝ} {G : Point n → ℝ} {U : Set (Point n)}

theorem transport_cd (h : SmoothRotations Q x) :
    ContDiffAt ℝ ∞ (fun y => transport (α:=α) (T:=T) (Q y)) x := by
  have hc : ContDiffAt ℝ ∞ (fun y => action (Q y)) x := by
    rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
    intro z
    exact ((h.conjugate_smooth.clm_apply contDiffAt_const).prodMk
      (h.inverse.clm_apply contDiffAt_const)).contDiffWithinAt
  exact composeField.contDiff.contDiffAt.comp x hc

theorem twist_static {a : Ambient n → Point n} {V : Jets n α T}
    (hα : 0 < α) (hα₁ : α ≤ 1) (ha : ∀ u : Directions n, ContDiffAt ℝ ∞ a u.val)
    (hV : ∀ p, V p = a p.val.space.val) (h : SmoothRotations Q x) :
    ContDiffAt ℝ ∞ (fun y => twist (Q y) V) x := by
  obtain ⟨_,_,hi⟩ := static_smooth hα hα₁ (f := id (α := Ambient n)) (fun _ => contDiffAt_id)
  obtain ⟨X,hX,_⟩ := hi T
  obtain ⟨G,hG,hg,h'⟩ := extend_field ha
  obtain ⟨_,_,hp⟩ := post_exists hG hg zero_le_one
  obtain ⟨P,hP⟩ := hp α (Cyl (Directions n) T) inferInstance
  let L := composeField (n := n) (α := α) (T := T) (E := Ambient n) (F := Ambient n)
  have hl := (L.contDiff.contDiffAt.comp x h.direct).clm_apply (contDiffAt_const (c := X))
  have hb := hP.smooth.contDiffAt.comp x hl
  apply hb.congr_of_eventuallyEq
  refine Eventually.of_forall fun y => ?_
  ext1 p
  simp only [Function.comp_apply,L,composeField_apply,hP.value,hX,id_eq,
    twist_apply,hV,rotateSlab,space_slabMk]
  exact (h' (rotatePoint (Q y) p.val.space)).symm



namespace Problem

theorem orbit (D : Problem α T G U s) (h : SmoothRotations Q x) :
    ContDiffAt ℝ ∞ (fun y => twist (Q y) D.Z) x :=
  twist_static D.exponent D.exponent_lt.le (data_cd D.smooth) D.initial h

theorem seed_orbit (D : Problem α T G U s) (h : SmoothRotations Q x) :
    ContDiffAt ℝ ∞ (fun y => twist (Q y) D.b) x := by
  have ha := D.exponent
  have hb := D.exponent_lt.le
  let f := speed G s
  have hf : Newton.Smooth f := D.speed_cd
  have hg := delta_cd hf
  obtain ⟨_,_,hF⟩ := static_smooth ha hb hg
  obtain ⟨F,hF',_⟩ := hF T
  obtain ⟨V,hV,_⟩ := time_field n ha hb D.time D.time_le
  have hseed (q) : D.b q = q.val.time • delta f q.val.space.val := by
    have H := D.seed_value q.val.space (slabTime q)
    rw [slabMk_space_slabTime,coe_slabTime,delta_smul ((hf _).of_le (by simp))] at H
    exact H
  have he (y) : twist (Q y) D.b = product V (twist (Q y) F) := by
    ext1 q
    rw [product_apply,hV,twist_apply,twist_apply,hseed,hF']
    simp only [rotateSlab,time_slabMk,coe_slabTime]
  simp_rw [he]
  exact (product V).contDiff.contDiffAt.comp x (twist_static ha hb hg hF' h)

end Problem

end ParabolicCurvature.Analysis
