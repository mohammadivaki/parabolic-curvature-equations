module

public import ParabolicCurvature.Analysis.Windows

/-! # Continuation under uniform bounds on the second derivatives

Concavity on the Hessian fibres and uniform containment of the spherical
jets in a compact subset of the admissible set imply estimates of every
order. We use uniqueness and local existence at the initial time. On
subsequent intervals we apply the interior estimates to a translated
solution on an annulus. -/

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

theorem estimates_of_compact (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ G Ω)
    (hs : Newton.Smooth s) (hi : ∀ x : Directions n, data s x.val ∈ Ω)
    (he : Parabolic G Ω) (hconc : Concave G Ω)
    {K : Set (Point n)} (hcompact : IsCompact K) (hsub : K ⊆ Ω)
    (hmem : ∀ T : ℝ, 0 < T → ∀ u, u 0 = normalize s → Flow G Ω (Icc 0 T) u →
      ∀ t ∈ Icc 0 T, ∀ x : Directions n, data (u t) x.val ∈ K) :
    Nonempty (Estimates G Ω s) := by
  obtain ⟨R,hR,v,hv,F₀⟩ := start ho hg hs hi (fun x => he _ (hi x))
  have hsph : sphere (0:Ambient n) 1 ⊆ offZero n := fun x hx => offZero_dir ⟨x,hx⟩
  obtain ⟨P,hP,hPI,hPO⟩ := exists_compact_between (isCompact_sphere _ _) (offZero_open n) hsph
  obtain ⟨U,hU,hUI,hUP⟩ := exists_compact_between (isCompact_sphere _ _) isOpen_interior hPI
  have hUO := hUP.trans (interior_subset.trans hPO)
  have hr : min R 1 ∈ Ioc (0:ℝ) 1 := ⟨lt_min hR one_pos,min_le_right _ _⟩
  choose A hA using EK.earlier ho hg he F₀ hU hUO
  choose B hB using EK.later ho hg he hconc hcompact hsub hP hPO hU hUP hr
  refine ⟨⟨K,hcompact,hsub,hmem,interior U,isOpen_interior,hUI,interior_subset.trans hUO,
    fun m => max (A m) (B m),?_⟩⟩
  intro T hT u hu F m t ht x hx
  refine EK.up_to_end F hT (hUO (interior_subset hx)) m ?_ t ht
  intro b hb
  rcases le_or_gt b R with h|h
  · exact (hA m T u F (hu.trans hv.symm) b (Ico_subset_Icc_self hb) h x
      (interior_subset hx)).trans (le_max_left _ _)
  exact (hB m T u F (hmem T hT u hu F) b ⟨(min_le_left _ _).trans h.le,hb.2⟩ x
    (interior_subset hx)).trans (le_max_right _ _)

theorem convergence_of_compact (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ G Ω)
    (hs : Newton.Smooth s) (hi : ∀ x : Directions n, data s x.val ∈ Ω)
    (he : Parabolic G Ω) (hconc : Concave G Ω)
    (h₀ : (∀ x : Directions n, G (data s x.val) ≤ 0) ∨
      (∀ x : Directions n, 0 ≤ G (data s x.val)))
    {K : Set (Point n)} (hcompact : IsCompact K) (hsub : K ⊆ Ω)
    (hmem : ∀ T : ℝ, 0 < T → ∀ u, u 0 = normalize s → Flow G Ω (Icc 0 T) u →
      ∀ t ∈ Icc 0 T, ∀ x : Directions n, data (u t) x.val ∈ K) :
    ∃ u v, u 0 = normalize s ∧ Global G Ω u ∧ Converges u v ∧ Steady G Ω v := by
  obtain ⟨A⟩ := estimates_of_compact ho hg hs hi he hconc hcompact hsub hmem
  exact existence_convergence ho hg hs hi he h₀ A

end ParabolicCurvature.Analysis
