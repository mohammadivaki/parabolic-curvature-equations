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

theorem flow_sign (E : ExtendedSpeed L F f G Ω) (hF : Assumption31i F)
    (B : Barriers f a b) (H : Flow G Ω (Icc 0 T) u) (h₀ : u 0 = fun _ => a)
    (hT : 0 < T) (x : Directions n) :
    MonotoneOn (fun t => u t x.val) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, 0 ≤ G (data (u t) x.val) := by
  have he := E.spectral.parabolic hF E.domain E.smooth
  have hi (y : Directions n) : 0 ≤ G (data (u 0) y.val) := by
    rw [h₀]
    exact initial_sign E.spectral.represents hF B.inner (ball_mem E.contains B.inner) B.lower y
  have hp (t : ℝ) (ht : t ∈ Ioo 0 T) : 0 ≤ G (data (u t) x.val) := by
    simpa using H.sign_before E.domain E.smooth he (a:=-1) (by simpa using hi) ht.1 ht.2 x
  have hd (t) (ht : t ∈ Ioo 0 T) : HasDerivAt (fun r => u r x.val) (G (data (u t) x.val)) t :=
    (H.eqn t (Ioo_subset_Icc_self ht) x).2.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hm : MonotoneOn (fun t => u t x.val) (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
    · exact fun t ht => (H.eqn t ht x).2.continuousWithinAt
    · rw [interior_Icc]
      exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact fun t ht => (hp t ht).trans_eq (hd t ht).deriv.symm
  refine ⟨hm,fun t ht => ?_⟩
  rcases ht.1.eq_or_lt with h|h
  · rw [← h]
    exact hi x
  rcases ht.2.eq_or_lt with heq|h'
  · subst t
    exact LabelFlow.left_time_derivative ⟨hT,le_rfl⟩ (H.eqn T ht x).2
      (fun r hr => hm hr ht hr.2)
  exact hp t ⟨h,h'⟩

end Analysis
end ParabolicCurvature
