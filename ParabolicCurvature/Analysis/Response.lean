module

public import ParabolicCurvature.Analysis.Maximum
public import ParabolicCurvature.ParabolicLocal

/-! # Uniqueness for the linearized parabolic equation, including the drift

The exponential weight bounds the full coefficient of the undifferentiated
function, as in RadiiFlow.LocalResponse.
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


namespace Problem

variable {s : Ambient n → ℝ} {G : Point n → ℝ} {U : Set (Point n)}
    (D : Problem α T G U s) {w : ℝ → Ambient n → ℝ} {F : Round n α T}

include D

private theorem signed_bound (w0 : ∀ u : Directions n, w 0 u.val = 0)
    (spatial : ∀ t : Icc (0:ℝ) T, ∀ u : Directions n, ContDiffAt ℝ 2 (w t) u.val)
    (hw : Continuous (fun q : Directions n × Icc (0:ℝ) T => w q.2 q.1.val))
    (equation : ∀ u : Directions n, ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (fun r => w r u.val)
      (rate G s u.val (delta (w t) u.val)) (Icc 0 T) t)
    (a : ℝ) (t : Icc (0:ℝ) T) (u : Directions n) : a * w t u.val ≤ 0 := by
  have hc : Continuous (fun x : Directions n => rate G s x.val) :=
    continuous_iff_continuousAt.mpr fun x =>
      (D.smoothRate x).continuousAt.comp (f:=Subtype.val) continuous_subtypeVal.continuousAt
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hc.clm_apply ((constantJet_cont n).comp continuous_subtypeVal)).continuousOn
  let C := B+1
  let H := fun q : Directions n × Icc (0:ℝ) T =>
    Real.exp (-C * q.2) * (a * w q.2 q.1.val)
  have hc : Continuous H :=
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_subtypeVal.comp continuous_snd))).mul (continuous_const.mul hw)
  obtain ⟨⟨y,r⟩,_,hm⟩ := isCompact_univ.exists_isMaxOn
    (show (univ : Set (Directions n × Icc (0:ℝ) T)).Nonempty from
      ⟨(u,⟨0,le_rfl,D.time.le⟩),mem_univ _⟩) hc.continuousOn
  by_contra! hpos
  have hm' : 0 < H (y,r) :=
    (mul_pos (Real.exp_pos _) hpos).trans_le (hm (mem_univ (u,t)))
  have hr : 0 < (r:ℝ) := by
    rcases r.prop.1.eq_or_lt with he | he
    · simp [H,← he,w0] at hm'
    exact he
  have hw' : 0 < a * w r y.val := pos_of_mul_pos_right hm' (Real.exp_pos _).le
  have hmax (z : Directions n) : a * w r z.val ≤ a * w r y.val :=
    le_of_mul_le_mul_left (hm (mem_univ (z,r))) (Real.exp_pos _)
  have hpot : rate G s y.val (constantJet y.val) < C :=
    ((Real.le_norm_self _).trans (hB y trivial)).trans_lt (lt_add_one _)
  have hb : a * rate G s y.val (delta (w r) y.val) < C * (a * w r y.val) :=
    (at_max D.elliptic (spatial r y) hmax).trans_lt (mul_lt_mul_of_pos_right hpot hw')
  have hd := ((hasDerivAt_id' (r:ℝ)).const_mul (-C)).exp
  rw [mul_one] at hd
  have hs := hd.hasDerivWithinAt.mul ((equation y r).const_mul a)
  have hn := LabelFlow.left_time_derivative ⟨hr,r.prop.2⟩ hs
    (fun s hs => hm (mem_univ (y,⟨s,hs⟩)))
  linarith only [hn,mul_lt_mul_of_pos_left hb (Real.exp_pos (-C * r))]

/-- A classical solution with the prescribed trace and forcing gives D.W F
on the sphere, including its first and second tangential derivatives. -/
theorem response_unique (w0 : ∀ u : Directions n, w 0 u.val = 0)
    (spatial : ∀ t : Icc (0:ℝ) T, ∀ u : Directions n, ContDiffAt ℝ 2 (w t) u.val)
    (hw : Continuous (fun q : Directions n × Icc (0:ℝ) T => w q.2 q.1.val))
    (equation : ∀ u : Directions n, ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (fun r => w r u.val)
      (rate G s u.val (delta (w t) u.val) + F (slabMk u t)) (Icc 0 T) t)
    (x : Directions n) (t : Icc (0:ℝ) T) :
    D.W F (slabMk x t) = delta (w t) x.val := by
  obtain ⟨v,h0,hv,hv'⟩ := D.solve.solve F
  have hc : Continuous (fun q : Directions n × Icc (0:ℝ) T => v q.2 q.1.val) := by
    apply (((D.W F).continuous.comp continuous_slabMk).fst.snd.fst).congr
    rintro ⟨u,r⟩
    change (D.W F (slabMk u r)).1.2.1 = v r u.val
    rw [(hv' u r).1]
    rfl
  have he (r : Icc (0:ℝ) T) (y : Directions n) : v r y.val - w r y.val = 0 := by
    have hi (a : ℝ) : a * (v r y.val - w r y.val) ≤ 0 := by
      apply D.signed_bound (w := fun s z => v s z - w s z) _ _ _ _ a r y
      · intro u
        rw [h0,w0,Pi.zero_apply,sub_zero]
      · exact fun s u => (hv s).contDiffAt.sub (spatial s u)
      · exact hc.sub hw
      · intro u s
        rw [delta_sub (hv s).contDiffAt (spatial s u),map_sub]
        exact ((hv' u s).2.sub (equation u s)).congr_deriv (add_sub_add_right_eq_sub _ _ _)
    linarith [hi 1,hi (-1)]
  rw [(hv' x t).1]
  exact delta_congr (hv t).contDiffAt (spatial t x) (fun u => sub_eq_zero.mp (he t u))

end Problem

end ParabolicCurvature.Analysis
