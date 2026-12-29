import ParabolicCurvature.Uniform

/-! # Monotonicity of the support on a closed interval -/
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Analysis

variable {n : ℕ} {a b T : ℝ} {F : (Fin n → ℝ) → ℝ} {f : PrescribedData n}
    {G : Point n → ℝ} {Ω : Set (Point n)} {s : Ambient n → ℝ}
    {L : Law} {u : ℝ → Ambient n → ℝ}

/-- Bounds on the radii and preservation of the sign of the normal speed on
every compact subinterval of strict convexity. Both follow from the
normal motion in local coordinates. -/
def MotionControl (G : Point n → ℝ) (Ω : Set (Point n)) (a : ℝ) : Prop :=
  ∃ d D : ℝ, 0 < d ∧ 0 < D ∧
  ∀ T : ℝ, 0 < T → ∀ u, u 0 = (fun _ => a) → Flow G Ω (Icc 0 T) u →
    ∀ t ∈ Ico 0 T, ∀ x : Directions n, 0 ≤ G (data (u t) x.val) ∧
      ∃ r, Radii (data (u t) x.val) r ∧ ∀ i, r i ∈ Icc d D

theorem MotionControl.radii (A : MotionControl G Ω a) : CurvatureControl G Ω a := by
  obtain ⟨d,D,hd,hD,h⟩ := A
  exact ⟨d,D,hd,hD,fun T hT u hu H t ht x => (h T hT u hu H t ht x).2⟩

theorem flow_sign (A : MotionControl G Ω a)
    (H : Flow G Ω (Icc 0 T) u) (h₀ : u 0 = fun _ => a)
    (hT : 0 < T) (x : Directions n) :
    MonotoneOn (fun t => u t x.val) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, 0 ≤ G (data (u t) x.val) := by
  obtain ⟨_,_,_,_,h⟩ := A
  have hp (t : ℝ) (ht : t ∈ Ico 0 T) := (h T hT u h₀ H t ht x).1
  have hd (t) (ht : t ∈ Ioo 0 T) : HasDerivAt (fun r => u r x.val) (G (data (u t) x.val)) t :=
    (H.eqn t (Ioo_subset_Icc_self ht) x).2.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hm : MonotoneOn (fun t => u t x.val) (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
    · exact fun t ht => (H.eqn t ht x).2.continuousWithinAt
    · rw [interior_Icc]
      exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact fun t ht => (hp t (Ioo_subset_Ico_self ht)).trans_eq (hd t ht).deriv.symm
  refine ⟨hm,fun t ht => ?_⟩
  rcases ht.2.eq_or_lt with heq|h'
  · subst t
    exact LabelFlow.left_time_derivative ⟨hT,le_rfl⟩ (H.eqn T ht x).2
      (fun r hr => hm hr ht hr.2)
  exact hp t ⟨ht.1,h'⟩

end Analysis
end ParabolicCurvature
