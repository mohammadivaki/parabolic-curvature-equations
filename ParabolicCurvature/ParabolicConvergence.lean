module

public import ParabolicCurvature.ParabolicContinuation
public import ParabolicCurvature.Analysis.Limit
public import ChristoffelMinkowski.Convergence

/-! # Convergence of bounded monotone trajectories to a stationary solution -/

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

def Global (G : Point n → ℝ) (Ω : Set (Point n)) (u : ℝ → Ambient n → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → Flow G Ω (Icc 0 T) u

def Converges (u : ℝ → Ambient n → ℝ) (s : Ambient n → ℝ) : Prop :=
  ∀ m : ℕ, TendstoUniformlyOn (fun t => iteratedFDeriv ℝ m (u t))
    (iteratedFDeriv ℝ m s) atTop (sphere (0:Ambient n) 1)

def Steady (G : Point n → ℝ) (Ω : Set (Point n)) (s : Ambient n → ℝ) : Prop :=
  Newton.Smooth s ∧ ∀ x : Directions n, data s x.val ∈ Ω ∧ G (data s x.val) = 0

def Signed (G : Point n → ℝ) (u : ℝ → Ambient n → ℝ) : Prop :=
  ∀ x : Directions n, (∀ t : ℝ, 0 < t → G (data (u t) x.val) ≤ 0) ∨
    (∀ t : ℝ, 0 < t → 0 ≤ G (data (u t) x.val))

namespace Global

variable (H : Global G Ω u)
include H

theorem derivative (x : Directions n) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun r => u r x.val) (G (data (u t) x.val)) t := by
  have hh := H (t+1) (by positivity)
  exact (hh.eqn t ⟨ht.le,(lt_add_one _).le⟩ x).2.hasDerivAt (Icc_mem_nhds ht (lt_add_one _))

theorem pointwise (B : Bounds Ω (Ici 0) u) (h : Signed G u) (x : Directions n) :
    ∃ a : ℝ, Tendsto (fun t => u t x.val) atTop (𝓝 a) := by
  obtain ⟨C,hC⟩ := B.compact.exists_bound_of_continuousOn
    (show ContinuousOn (fun z : Point n => z.1.2.1) B.K from continuous_fst.snd.fst.continuousOn)
  have hc (t : ℝ) (ht : 0 < t) : |u t x.val| ≤ C := hC _ (B.data_mem t ht.le x)
  rcases h x with h|h
  · exact energy_has_limit (H.derivative x) h ⟨-C,by
      rintro _ ⟨t,ht,rfl⟩
      exact (abs_le.mp (hc t ht)).1⟩
  obtain ⟨a,ha⟩ := energy_has_limit
    (f:=fun t => -u t x.val) (d:=fun t => -G (data (u t) x.val))
    (fun t ht => (H.derivative x t ht).neg) (fun t ht => neg_nonpos.mpr (h t ht))
    ⟨-C,by
      rintro _ ⟨t,ht,rfl⟩
      exact neg_le_neg (abs_le.mp (hc t ht)).2⟩
  exact ⟨-a,by simpa only [neg_neg] using ha.neg⟩

open MeasureTheory

theorem speed_integral (h : Signed G u) (x : Directions n) {a : ℝ}
    (ha : Tendsto (fun t => u t x.val) atTop (𝓝 a)) :
    IntegrableOn (fun t => G (data (u t) x.val)) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), G (data (u t) x.val)) = a - u 0 x.val := by
  have hc : ContinuousWithinAt (fun t => u t x.val) (Ici 0) 0 :=
    ((H 1 one_pos).eqn 0 ⟨le_rfl,zero_le_one⟩ x).2.continuousWithinAt.mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE one_pos)
  have hi : IntegrableOn (fun t => G (data (u t) x.val)) (Ioi 0) := by
    rcases h x with h|h
    · exact integrableOn_Ioi_deriv_of_nonpos hc (H.derivative x) h ha
    exact integrableOn_Ioi_deriv_of_nonneg hc (H.derivative x) h ha
  exact ⟨hi,integral_Ioi_of_hasDerivAt_of_tendsto hc (H.derivative x) hi ha⟩

theorem smooth_limit (B : Bounds Ω (Ici 0) u) (h : Signed G u) :
    ∃ s, Newton.Smooth s ∧ (∀ x : Directions n, data s x.val ∈ Ω) ∧ Converges u s ∧
      ∀ x : Ambient n, Tendsto (fun t => u t x) atTop (𝓝 (s x)) := by
  choose a ha using H.pointwise B h
  let s := fun y => a (directionOf y)
  have hu (t : ℝ) (ht : t ∈ Ici 0) := H (t+1) (add_pos_of_nonneg_of_pos ht one_pos)
  have hp (x : Ambient n) : Tendsto (fun t => u t x) atTop (𝓝 (s x)) := by
    apply (ha (directionOf x)).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact ((hu t ht).radial t ⟨ht,(lt_add_one _).le⟩ x).symm
  obtain ⟨hs,hlim⟩ := smooth_limit_of_pointwise B.isOpen B.contains
    (fun t ht => ((hu t ht).spatial t ⟨ht,(lt_add_one _).le⟩).mono B.avoids)
    B.derivatives (fun x _ => hp x)
  refine ⟨s,fun x => hs x.val x.prop,?_,hlim,hp⟩
  intro x
  have hd := data_tendsto (f:=u) (g:=s) (x:=x.val) (fun m => (hlim m).tendsto_at x.prop)
  have hm : ∀ᶠ t in atTop, data (u t) x.val ∈ B.K :=
    (eventually_ge_atTop (0:ℝ)).mono (fun t ht => B.data_mem t ht x)
  exact B.inside (B.compact.isClosed.mem_of_tendsto hd hm)

theorem convergence (hg : ContDiffOn ℝ ∞ G Ω) (B : Bounds Ω (Ici 0) u) (h : Signed G u) :
    ∃ s, Steady G Ω s ∧ Converges u s := by
  obtain ⟨s,hs,hm',hlim,hp⟩ := H.smooth_limit B h
  refine ⟨s,⟨hs,?_⟩,hlim⟩
  intro x
  have hd := data_tendsto (f:=u) (g:=s) (x:=x.val) (fun m => (hlim m).tendsto_at x.prop)
  have hm : ∀ᶠ t in atTop, data (u t) x.val ∈ B.K :=
    (eventually_ge_atTop (0:ℝ)).mono (fun t ht => B.data_mem t ht x)
  have hi := hm' x
  exact ⟨hi,stationary (H.speed_integral h x (hp x.val)).1
    ((hg.continuousOn _ hi).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hd,hm.mono (fun _ ht => B.inside ht)⟩))⟩

end Global

end ParabolicCurvature.Analysis
