module

public import ParabolicCurvature.Analysis.Spatial
public import ChristoffelMinkowski.LabelFlowBootstrap

/-! # Smoothness up to the initial time for a general scalar parabolic equation

The time induction follows LabelFlow.temporal_bootstrap. The full spatial
jet is used here, allowing arbitrary smooth dependence on its components.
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


open LabelFlow Continuation

variable {S : ℝ → Ambient n → ℝ} {m : ℕ∞}
  {G : Point n → ℝ} {Ω : Set (Point n)}

theorem mixed_data (hs : Mixed m T (offZero n) S) :
    Mixed m T (offZero n) (fun t => data (S t)) := by
  have hx : Mixed m T (offZero n) (fun _ => id) := global_mixed hs.domain contDiff_id
  have hj : Mixed m T (offZero n) (fun t => jet (S t)) :=
    hs.pair (hs.derivative.pair hs.derivative.derivative)
  have he : ContDiff ℝ ∞ (fun z : Ambient n × Derivatives n =>
      (((z.1,0,0),0) : Point n) + lift z.1 z.2) :=
    ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_const).add
      (((lift_cd n).comp contDiff_fst).clm_apply contDiff_snd)
  have hd := (hx.pair hj).smooth_comp he
  simp_rw [show (fun t => data (S t)) = fun t y => ((y,0,0),0) + delta (S t) y from
    funext fun _ => funext (data_eq _)]
  exact hd

theorem mixed_speed (hs : Mixed m T (offZero n) S) (ho : IsOpen Ω)
    (hg : ContDiffOn ℝ ∞ G Ω) (hi : ∀ t ∈ Icc 0 T, ∀ u : Directions n, data (S t) u.val ∈ Ω) :
    Mixed m T (offZero n) (fun t x => G (data (S t) (unit x))) :=
  ((mixed_data hs).precomp (offZero_open n) (unit_on n) (unit_in n)).comp ho hg
    (fun t ht _ hx => hi t ht ⟨_,unit_mem hx⟩)

theorem time_smooth {g : Ambient n → C(Icc (0:ℝ) T,ℝ)} (hT : 0 < T)
    (hg : ∀ u : Directions n, ContDiffAt ℝ ∞ g u.val)
    (he : ∀ t : Icc (0:ℝ) T, ∀ y, g y t = S t y)
    (hr : ∀ t ∈ Icc 0 T, ∀ u : Directions n, ∀ r : ℝ, 0 < r → S t (r • u.val) = S t u.val)
    (ho : IsOpen Ω) (hg' : ContDiffOn ℝ ∞ G Ω)
    (hi : ∀ t ∈ Icc 0 T, ∀ u : Directions n, data (S t) u.val ∈ Ω)
    (heq : ∀ t ∈ Icc 0 T, ∀ u : Directions n, HasDerivWithinAt (fun r => S r u.val)
      (G (data (S t) u.val)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, ∀ u : Directions n, ContDiffWithinAt ℝ ∞ S.uncurry
      (Icc 0 T ×ˢ univ) (t,u.val) := by
  have hh (t) (ht : t ∈ Icc 0 T) (x : Ambient n) (hx : x ∈ offZero n) :
      S t x = S t (unit x) := by
    have hu := hr t ht ⟨_,unit_mem hx⟩ ‖x‖ (norm_pos_iff.mpr hx)
    simpa only [unit,smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)] using hu
  have hC : ContDiffOn ℝ ∞ g (offZero n) := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    apply ((hg ⟨_,unit_mem hx⟩).comp x (unit_smooth hx)).congr_of_eventuallyEq
    filter_upwards [(offZero_open n).mem_nhds hx] with y hy
    ext t
    exact (he t y).trans ((hh t t.prop y hy).trans (he t _).symm)
  have hD (t) (ht : t ∈ Icc 0 T) (x : Ambient n) (hx : x ∈ offZero n) :
      HasDerivWithinAt (fun r => S r x) (G (data (S t) (unit x))) (Icc 0 T) t := by
    exact (heq t ht ⟨_,unit_mem hx⟩).congr (fun r h => hh r h x hx) (hh t ht x hx)
  have hs (m : ℕ) : Mixed m T (offZero n) S := by
    induction m with
    | zero => exact Mixed.of_continuousMap (offZero_open n) hC he
    | succ m ih =>
      rw [Nat.cast_succ]
      exact Mixed.step hT ih (mixed_speed ih ho hg' hi) hD
  intro t ht u
  apply contDiffWithinAt_infty.mpr
  intro m
  have hJ : ContDiffOn ℝ m S.uncurry (Icc 0 T ×ˢ offZero n) := by
    simpa using (hs m).joint
  apply (hJ (t,u.val) ⟨ht,offZero_dir u⟩).mono_of_mem_nhdsWithin
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨Prod.snd ⁻¹' offZero n,
    continuous_snd.continuousAt.preimage_mem_nhds ((offZero_open n).mem_nhds (offZero_dir u)),
    fun _ h => ⟨h.2.1,h.1⟩⟩

theorem smooth_local_existence (G : Point n → ℝ) (Ω : Set (Point n)) (ho : IsOpen Ω)
    (hg : ContDiffOn ℝ ∞ G Ω) {s : Ambient n → ℝ}
    (hs : Newton.Smooth s) (hi : ∀ x : Directions n, data s x.val ∈ Ω)
    (he : ∀ x v : Directions n, ⟪x.val,v.val⟫ = 0 →
      0 < fderiv ℝ G (data s x.val) ((0,0,(innerSL ℝ v.val).smulRight v.val),0)) :
    ∃ T : ℝ, 0 < T ∧ ∃ u : ℝ → Ambient n → ℝ,
      (∀ x : Directions n, u 0 x.val = s x.val) ∧
      (∀ t, ∀ x : Directions n, ∀ r : ℝ, 0 < r → u t (r • x.val) = u t x.val) ∧
      (∀ t ∈ Icc 0 T, Newton.Smooth (u t)) ∧
      (∀ t ∈ Icc 0 T, ∀ x : Directions n, ContDiffWithinAt ℝ ∞ u.uncurry
        (Icc 0 T ×ˢ univ) (t,x.val)) ∧
      ∀ t ∈ Icc 0 T, ∀ x : Directions n, data (u t) x.val ∈ Ω ∧
        HasDerivWithinAt (fun r => u r x.val) (G (data (u t) x.val)) (Icc 0 T) t := by
  obtain ⟨T,hT,⟨D⟩⟩ := short_problem (α:=1/2) (by norm_num) (by norm_num) ho hg hs hi he
  obtain ⟨H⟩ := D.evolution
  refine ⟨T,hT,H.normalized,?_,H.normalized_ray,
    fun t ht => H.normalized_spatial ⟨t,ht⟩,?_,fun t ht x => H.normalized_equation x ⟨t,ht⟩⟩
  · intro x
    rw [H.normalized_value,H.initial]
  · exact time_smooth hT H.smooth_path H.path_value (fun t _ => H.normalized_ray t)
      ho hg (fun t ht x => (H.normalized_equation x ⟨t,ht⟩).1)
        (fun t ht x => (H.normalized_equation x ⟨t,ht⟩).2)

end ParabolicCurvature.Analysis
