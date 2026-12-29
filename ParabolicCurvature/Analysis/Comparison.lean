module

public import ParabolicCurvature.ParabolicFlow

/-! # Maximum principle for scalar parabolic inequalities on the sphere -/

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

private theorem finish {a d e w C : ℝ} (he : 0 < e) (h : a * d < C * (a * w))
    (h' : 0 ≤ e * -C * (a * w) + e * (a * d)) : False := by
  linarith only [h',mul_lt_mul_of_pos_left h he]

theorem signed_maximum {a C : ℝ}
    (hw : Continuous (fun q : Directions n × Icc (0:ℝ) T => u q.2 q.1.val))
    (h₀ : ∀ x : Directions n, a * u 0 x.val ≤ 0)
    (h : ∀ t ∈ Ioc 0 T, ∀ x : Directions n, 0 < a * u t x.val →
      (∀ y : Directions n, a * u t y.val ≤ a * u t x.val) →
      ∃ d : ℝ, HasDerivWithinAt (fun r => u r x.val) d (Icc 0 T) t ∧
        a * d < C * (a * u t x.val))
    (t : Icc (0:ℝ) T) (x : Directions n) : a * u t x.val ≤ 0 := by
  let H := fun q : Directions n × Icc (0:ℝ) T =>
    Real.exp (-C * q.2) * (a * u q.2 q.1.val)
  have hc : Continuous H :=
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_subtypeVal.comp continuous_snd))).mul (continuous_const.mul hw)
  obtain ⟨⟨y,r⟩,_,hm⟩ := isCompact_univ.exists_isMaxOn
    (show (Set.univ : Set (Directions n × Icc (0:ℝ) T)).Nonempty from ⟨(x,t),trivial⟩) hc.continuousOn
  by_contra! hpos
  have hm' : 0 < H (y,r) :=
    (mul_pos (Real.exp_pos _) hpos).trans_le (hm (mem_univ (x,t)))
  have hw' : 0 < a * u r y.val := pos_of_mul_pos_right hm' (Real.exp_pos _).le
  have hr : 0 < (r:ℝ) := by
    rcases r.prop.1.eq_or_lt with he|he
    · rw [← he] at hw'
      exact ((h₀ y).not_gt hw').elim
    exact he
  have hmax (z : Directions n) : a * u r z.val ≤ a * u r y.val :=
    le_of_mul_le_mul_left (hm (mem_univ (z,r))) (Real.exp_pos _)
  obtain ⟨d,hd,hb⟩ := h r ⟨hr,r.prop.2⟩ y hw' hmax
  have hd' := ((hasDerivAt_id' (r:ℝ)).const_mul (-C)).exp
  rw [mul_one] at hd'
  have hs := hd'.hasDerivWithinAt.mul (hd.const_mul a)
  have hn := LabelFlow.left_time_derivative ⟨hr,r.prop.2⟩ hs
    (fun s hs => hm (mem_univ (y,⟨s,hs⟩)))
  exact finish (Real.exp_pos _) hb hn

end ParabolicCurvature.Analysis
