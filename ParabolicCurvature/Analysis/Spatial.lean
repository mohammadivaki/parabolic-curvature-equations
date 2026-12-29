module

public import ParabolicCurvature.Analysis.Orbit

/-! # Smoothness on the sphere with values in continuous time paths

We use the local sections of the rotation group as in ShortSmoothOrbit.
-/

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


namespace Evolution

open Continuation

variable {s : Ambient n → ℝ} {G : Point n → ℝ} {Ω : Set (Point n)}
    {D : Problem α T G Ω s} (U : Evolution D)

def pathL (u : Directions n) : Jets n α T →L[ℝ] C(Icc (0:ℝ) T,ℝ) :=
  let L : Jets n α T →ₗ[ℝ] C(Icc (0:ℝ) T,ℝ) := {
    toFun := fun Y => ⟨fun t => (Y (slabMk u t)).1.2.1,
      (Y.continuous.comp (continuous_slabMk.comp
        (continuous_const.prodMk continuous_id))).fst.snd.fst⟩
    map_add' := by
      intro Y Z
      ext t
      simp only [ContinuousMap.coe_mk,add_apply,HolderSpace.add_apply]
      rfl
    map_smul' := by
      intro a Y
      ext t
      simp only [ContinuousMap.coe_mk,smul_apply,HolderSpace.smul_apply,
        RingHom.id_apply]
      rfl }
  L.mkContinuous 1 fun Y => by
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    have hh := Y.norm_apply_le (slabMk u t)
    rw [Prod.norm_def,Prod.norm_def,Prod.norm_def] at hh
    exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hh))

theorem pathL_apply (u : Directions n) (Y : Jets n α T) (t : Icc (0:ℝ) T) :
    pathL u Y t = (Y (slabMk u t)).1.2.1 := rfl

def path (U : Evolution D) (y : Ambient n) := pathL (directionOf y) U.Y

def normalized (U : Evolution D) (t : ℝ) (y : Ambient n) := U.u t (directionOf y).val

theorem path_value (t : Icc (0:ℝ) T) (y : Ambient n) : U.path y t = U.normalized t y := by
  rw [path,pathL_apply,U.trace]
  rfl

theorem normalized_value (t : ℝ) (u : Directions n) : U.normalized t u.val = U.u t u.val := by
  rw [normalized,direction_unit]

theorem normalized_ray (t : ℝ) (u : Directions n) (r : ℝ) (hr : 0 < r) :
    U.normalized t (r • u.val) = U.normalized t u.val := by
  rw [normalized_value,normalized,directionOf_pos_smul hr]

theorem smooth_path (u : Directions n) : ContDiffAt ℝ ∞ U.path u.val := by
  obtain ⟨Q,hq,hl,hr,he⟩ := LabelFlow.local_rotations u
  have h : SmoothRotations Q u.val := ⟨hq,hl,hr⟩
  have hu : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  apply ((pathL u).contDiff.contDiffAt.comp u.val (U.smooth_orbit h)).congr_of_eventuallyEq
  filter_upwards [he,eventually_ne_nhds hu] with y hy hy₀
  ext1 t
  rw [U.path_value,normalized,Function.comp_apply,pathL_apply,twist_at,
    U.trace]
  change U.u t (directionOf y).val = U.u t (Q y u.val)
  rw [directionOf,dite_eq_right hy₀,hy]
  rfl

theorem normalized_spatial (t : Icc (0:ℝ) T) (u : Directions n) :
    ContDiffAt ℝ ∞ (U.normalized t) u.val := by
  let L : C(Icc (0:ℝ) T,ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ t
  have he : U.normalized t = L ∘ U.path := (funext (U.path_value t)).symm
  rw [he]
  exact L.contDiff.contDiffAt.comp _ (U.smooth_path u)

theorem normalized_equation (x : Directions n) (t : Icc (0:ℝ) T) :
    data (U.normalized t) x.val ∈ Ω ∧ HasDerivWithinAt (fun r => U.normalized r x.val)
      (G (data (U.normalized t) x.val)) (Icc 0 T) t := by
  have he := delta_congr ((U.normalized_spatial t x).of_le (by simp))
    (U.spatial t x) (U.normalized_value t)
  have hh : data (U.normalized t) x.val = data (U.u t) x.val := by rw [data_eq,data_eq,he]
  rw [hh]
  simp_rw [U.normalized_value]
  exact U.equation x t

end Evolution

end ParabolicCurvature.Analysis
