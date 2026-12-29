module

public import ParabolicCurvature.ParabolicSmooth

/-! # Smooth solutions on a closed time interval -/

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

open LabelFlow Continuation

variable {G : Point n → ℝ} {Ω : Set (Point n)} {s : Ambient n → ℝ}
    {u v : ℝ → Ambient n → ℝ} {I J : Set ℝ} {R : ℝ}

/-- A solution in radial coordinates with all spatial derivatives
continuous on the time interval. The equation gives joint smoothness. -/
structure Flow (G : Point n → ℝ) (Ω : Set (Point n)) (I : Set ℝ)
    (u : ℝ → Ambient n → ℝ) : Prop where
  radial : ∀ t ∈ I, ∀ y, u t y = u t (directionOf y).val
  spatial : ∀ t ∈ I, ContDiffOn ℝ ∞ (u t) (offZero n)
  joint : ∀ m : ℕ, ContinuousOn (fun q : ℝ × Ambient n =>
    iteratedFDeriv ℝ m (u q.1) q.2) (I ×ˢ offZero n)
  eqn : ∀ t ∈ I, ∀ x : Directions n, data (u t) x.val ∈ Ω ∧
    HasDerivWithinAt (fun r => u r x.val) (G (data (u t) x.val)) I t

def Parabolic (G : Point n → ℝ) (Ω : Set (Point n)) : Prop :=
  ∀ z ∈ Ω, ∀ v : Directions n, ⟪z.1.1,v.val⟫ = 0 →
    0 < fderiv ℝ G z ((0,0,(innerSL ℝ v.val).smulRight v.val),0)

def normalize (s : Ambient n → ℝ) (y : Ambient n) := s (directionOf y).val

theorem start (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ G Ω)
    (hs : Newton.Smooth s) (hi : ∀ x : Directions n, data s x.val ∈ Ω)
    (he : Elliptic (rate G s)) :
    ∃ T : ℝ, 0 < T ∧ ∃ u, u 0 = normalize s ∧ Flow G Ω (Icc 0 T) u := by
  obtain ⟨T,hT,⟨D⟩⟩ := short_problem (α:=1/2) (by norm_num) (by norm_num) ho hg hs hi he
  obtain ⟨H⟩ := D.evolution
  have hc : ContDiffOn ℝ ∞ H.path (offZero n) := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    apply ((H.smooth_path ⟨_,unit_mem hx⟩).comp x (unit_smooth hx)).congr_of_eventuallyEq
    filter_upwards [(offZero_open n).mem_nhds hx] with y hy
    ext t
    rw [H.path_value,Function.comp_apply,H.path_value,H.normalized_value _ ⟨_,unit_mem hy⟩]
    simp [Evolution.normalized,directionOf,show y ≠ 0 from hy]
  have h := Mixed.of_continuousMap (offZero_open n) hc H.path_value
  refine ⟨T,hT,H.normalized,?_,?_,h.slices,fun m => ?_,
    fun t ht x => H.normalized_equation x ⟨t,ht⟩⟩
  · funext y
    rw [Evolution.normalized,H.initial]
    rfl
  · intro t _ y
    rw [H.normalized_value]
    rfl
  · exact (h.jets m).continuousOn

namespace Flow

theorem smooth (H : Flow G Ω I u) {t : ℝ} (ht : t ∈ I) : Newton.Smooth (u t) :=
  fun x => (H.spatial t ht).contDiffAt ((offZero_open n).mem_nhds (offZero_dir x))

theorem base (H : Flow G Ω (Icc 0 T) u) : Mixed 0 T (offZero n) u := by
  refine ⟨offZero_open _,H.spatial,fun m => ?_⟩
  rw [WithTop.coe_zero,contDiffOn_zero]
  exact H.joint m

theorem mixed (H : Flow G Ω (Icc 0 T) u) (hT : 0 < T) (ho : IsOpen Ω)
    (hg : ContDiffOn ℝ ∞ G Ω) (m : ℕ) : Mixed m T (offZero n) u := by
  induction m with
  | zero => exact H.base
  | succ m ih =>
    rw [Nat.cast_succ]
    apply Mixed.step hT ih (mixed_speed ih ho hg (fun t ht x => (H.eqn t ht x).1))
    intro t ht x hx
    have hu : unit x = (directionOf x).val := by simp [directionOf,show x ≠ 0 from hx]
    rw [hu]
    exact ((H.eqn t ht (directionOf x)).2).congr
      (fun r hr => H.radial r hr x) (H.radial t ht x)

theorem joint_smooth (H : Flow G Ω (Icc 0 T) u) (hT : 0 < T) (ho : IsOpen Ω)
    (hg : ContDiffOn ℝ ∞ G Ω) :
    ∀ t ∈ Icc 0 T, ∀ x : Directions n, ContDiffWithinAt ℝ ∞ u.uncurry
      (Icc 0 T ×ˢ univ) (t,x.val) := by
  intro t ht x
  apply contDiffWithinAt_infty.mpr
  intro m
  have hJ : ContDiffOn ℝ m u.uncurry (Icc 0 T ×ˢ offZero n) := by
    simpa using (H.mixed hT ho hg m).joint
  apply (hJ (t,x.val) ⟨ht,offZero_dir x⟩).mono_of_mem_nhdsWithin
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨Prod.snd ⁻¹' offZero n,
    continuous_snd.continuousAt.preimage_mem_nhds ((offZero_open n).mem_nhds (offZero_dir x)),
    fun _ h => ⟨h.2.1,h.1⟩⟩

end Flow

end ParabolicCurvature.Analysis
