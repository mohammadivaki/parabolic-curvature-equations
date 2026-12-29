module

public import ParabolicCurvature.ParabolicUnique

/-! # Long-time existence and convergence for autonomous scalar flows on the sphere

The a priori estimates below concern classical solutions on finite intervals.
They are uniform in the length of the interval. The local existence theorem and
preservation of the sign of the speed do not require these estimates. -/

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

structure Estimates (G : Point n → ℝ) (Ω : Set (Point n)) (s : Ambient n → ℝ) where
  K : Set (Point n)
  compact : IsCompact K
  inside : K ⊆ Ω
  data_mem : ∀ T : ℝ, 0 < T → ∀ u, u 0 = normalize s → Flow G Ω (Icc 0 T) u →
    ∀ t ∈ Icc 0 T, ∀ x : Directions n, data (u t) x.val ∈ K
  neighborhood : Set (Ambient n)
  isOpen : IsOpen neighborhood
  contains : sphere (0:Ambient n) 1 ⊆ neighborhood
  avoids : neighborhood ⊆ offZero n
  C : ℕ → ℝ
  derivatives : ∀ T : ℝ, 0 < T → ∀ u, u 0 = normalize s → Flow G Ω (Icc 0 T) u →
    ∀ m t, t ∈ Icc 0 T → ∀ x ∈ neighborhood, ‖iteratedFDeriv ℝ m (u t) x‖ ≤ C m

def Estimates.bounds (A : Estimates G Ω s) (h₀ : u 0 = normalize s)
    (h : ∀ t ∈ I, ∃ T : ℝ, 0 < T ∧ t ∈ Icc 0 T ∧ Flow G Ω (Icc 0 T) u) :
    Bounds Ω I u := by
  refine ⟨A.K,A.compact,A.inside,?_,A.neighborhood,A.isOpen,A.contains,A.avoids,A.C,?_⟩
  · intro t ht
    obtain ⟨T,hT,htT,F⟩ := h t ht
    exact A.data_mem T hT u h₀ F t htT
  intro m t ht
  obtain ⟨T,hT,htT,F⟩ := h t ht
  exact A.derivatives T hT u h₀ F m t htT

theorem existence_convergence (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ G Ω)
    (hs : Newton.Smooth s) (hi : ∀ x : Directions n, data s x.val ∈ Ω)
    (he : Parabolic G Ω)
    (h₀ : (∀ x : Directions n, G (data s x.val) ≤ 0) ∨
      (∀ x : Directions n, 0 ≤ G (data s x.val)))
    (A : Estimates G Ω s) :
    ∃ u v, u 0 = normalize s ∧ Global G Ω u ∧ Converges u v ∧ Steady G Ω v := by
  obtain ⟨u,hu,h⟩ := global_existence ho hg hs hi he (fun T _ u hu F => by
    refine ⟨A.bounds hu fun t ht => ?_⟩
    obtain ⟨b,hb,hb',H⟩ := F.at_time ht
    exact ⟨b,hb.1,⟨ht.1,hb'.le⟩,H⟩)
  have H : Global G Ω u := h
  have hd (x : Directions n) : data (u 0) x.val = data s x.val := by
    have hu' := (H 1 one_pos).smooth (t:=0) ⟨le_rfl,zero_le_one⟩ x
    rw [data_eq,data_eq,delta_congr (hu'.of_le (by simp)) ((hs x).of_le (by simp))
      (fun y => by rw [hu,normalize,direction_unit])]
  have signed := H.signed ho hg he (by simp_rw [hd]; exact h₀)
  have B : Bounds Ω (Ici 0) u := A.bounds hu (fun t ht =>
    ⟨t+1,add_pos_of_nonneg_of_pos ht one_pos,⟨ht,(lt_add_one _).le⟩,
      H _ (add_pos_of_nonneg_of_pos ht one_pos)⟩)
  obtain ⟨v,hv,hconv⟩ := H.convergence hg B signed
  exact ⟨u,v,hu,H,hconv,hv⟩

end ParabolicCurvature.Analysis
