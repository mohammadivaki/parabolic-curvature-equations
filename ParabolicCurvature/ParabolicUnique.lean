module

public import ParabolicCurvature.Analysis.Bridge

/-! # Uniqueness for smooth parabolic solutions

The domain of ellipticity need not be convex. At every time of agreement
the segments between corresponding jets lie in the domain for a short time
by compactness of the sphere. The comparison principle then gives uniqueness
by continuation in time. -/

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

namespace Flow

theorem pathContinuous (F : Flow G Ω (Icc 0 T) u) : ContinuousOn u (Icc 0 T) := by
  apply continuousOn_pi.mpr
  intro x
  have hc : ContinuousOn (fun t => u t (directionOf x).val) (Icc 0 T) :=
    fun t ht => (F.eqn t ht (directionOf x)).2.continuousWithinAt
  exact hc.congr (fun t ht => F.radial t ht x)

theorem linked_of_eq (F : Flow G Ω (Icc 0 T) u) {t : ℝ} (ht : t ∈ Icc 0 T)
    (h : u t = v t) : Linked Ω (u t) (v t) := by
  intro r _ x
  rw [← h,betweenData,sub_self,smul_zero,zero_add]
  exact (F.eqn t ht x).1

theorem linked_near (F : Flow G Ω (Icc 0 T) u) (H : Flow G Ω (Icc 0 T) v)
    (ho : IsOpen Ω) {t : ℝ} (ht : t ∈ Icc 0 T) (h : u t = v t) :
    ∃ W ∈ 𝓝 t, ∀ b ∈ W, b ∈ Icc 0 T → Linked Ω (u b) (v b) := by
  let a : Icc (0:ℝ) T := ⟨t,ht⟩
  have hh : {a} ×ˢ univ ⊆ (fun q : Icc (0:ℝ) T × Icc (0:ℝ) 1 × Directions n =>
      betweenData (u q.1) (v q.1) q.2.1 q.2.2.val) ⁻¹' Ω := by
    rintro ⟨b,r,x⟩ ⟨h',_⟩
    change b = a at h'
    subst b
    exact F.linked_of_eq ht h r r.prop x
  obtain ⟨A,B,hA,_,ha,hB,hab⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (ho.preimage (F.betweenContinuous H)) hh
  obtain ⟨W,hW,hAW⟩ := (isOpen_induced_iff (f:=(Subtype.val : Icc 0 T → ℝ))).mp hA
  have haw : a ∈ Subtype.val ⁻¹' W := by rw [hAW]; exact ha rfl
  refine ⟨W,hW.mem_nhds haw,?_⟩
  intro b hb hbt c hc x
  have ha' : (⟨b,hbt⟩ : Icc (0:ℝ) T) ∈ A := by rw [← hAW]; exact hb
  exact hab (a:=(⟨b,hbt⟩,⟨c,hc⟩,x)) ⟨ha',hB trivial⟩

theorem eq_of_linked (F : Flow G Ω (Icc 0 T) u) (H : Flow G Ω (Icc 0 T) v)
    (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ G Ω) (he : Parabolic G Ω)
    (hl : ∀ t ∈ Icc 0 T, Linked Ω (u t) (v t)) (h₀ : u 0 = v 0) :
    EqOn u v (Icc 0 T) := by
  intro t ht
  funext z
  rw [F.radial t ht,H.radial t ht]
  have h (a : ℝ) := F.comparison H ho hg he hl (a:=a)
    (fun x => by rw [h₀,sub_self,mul_zero]) ⟨t,ht⟩ (directionOf z)
  exact sub_eq_zero.mp (le_antisymm (by simpa using h 1) (by simpa using h (-1)))

theorem unique (F : Flow G Ω (Icc 0 T) u) (H : Flow G Ω (Icc 0 T) v)
    (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ G Ω) (he : Parabolic G Ω)
    (h₀ : u 0 = v 0) : EqOn u v (Icc 0 T) := by
  let S := {t | u t = v t}
  have hc : IsClosed (S ∩ Icc 0 T) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_eq F.pathContinuous H.pathContinuous
  change Icc 0 T ⊆ S
  apply hc.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset h₀
  intro t ht huv
  obtain ⟨W,hW,hw⟩ := F.linked_near H ho (Ico_subset_Icc_self ht) (huv (right_mem_Icc.mpr ht.1))
  obtain ⟨b,hb,hbW⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset ht.2).mp
    (show W ∈ 𝓝[>] t from mem_nhdsWithin_of_mem_nhds hW)
  apply (mem_nhdsGT_iff_exists_Ioo_subset' ht.2).mpr
  refine ⟨b,hb.1,?_⟩
  intro r hr
  have hsub : Icc 0 r ⊆ Icc 0 T := Icc_subset_Icc_right (hr.2.le.trans hb.2)
  have hl (q : ℝ) (hq : q ∈ Icc 0 r) : Linked Ω (u q) (v q) := by
    rcases le_or_gt q t with h|h
    · exact F.linked_of_eq (hsub hq) (huv ⟨hq.1,h⟩)
    exact hw q (hbW ⟨h,hq.2.trans_lt hr.2⟩) (hsub hq)
  exact (F.restrict hsub (fun _ _ => rfl)).eq_of_linked (H.restrict hsub (fun _ _ => rfl))
    ho hg he hl h₀ (right_mem_Icc.mpr (ht.1.trans hr.1.le))

end Flow

theorem Global.unique (F : Global G Ω u) (H : Global G Ω v) (ho : IsOpen Ω)
    (hg : ContDiffOn ℝ ∞ G Ω) (he : Parabolic G Ω) (h₀ : u 0 = v 0) : EqOn u v (Ici 0) := by
  intro t ht
  have ht' := add_pos_of_nonneg_of_pos (show 0 ≤ t from ht) one_pos
  exact (F _ ht').unique (H _ ht') ho hg he h₀ ⟨ht,(lt_add_one _).le⟩

end ParabolicCurvature.Analysis
