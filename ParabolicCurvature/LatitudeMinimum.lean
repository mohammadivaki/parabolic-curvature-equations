import ParabolicCurvature.Barriers
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

namespace Latitude
open Real MeasureTheory

def I := Ioo (-(π / 2)) (π / 2)
theorem opened : IsOpen I := isOpen_Ioo
theorem cos_pos {x : ℝ} (hx : x ∈ I) : 0 < cos x :=
  cos_pos_of_mem_Ioo hx

private theorem decreases {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (g x) x)
    (hn : ∀ x ∈ Icc a b, g x ≤ 0) : ∀ x ∈ Icc a b, f x ≤ f a := by
  have hm : AntitoneOn f (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f':=g) (convex_Icc a b)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => hn x (interior_subset hx))
  exact fun _ hx => hm (left_mem_Icc.mpr hab) hx hx.1

/-- The strong minimum principle on a latitude interval. The coefficients
need only be bounded on compact subintervals. -/
theorem strong_minimum {G D E A B : ℝ → ℝ} (hG : ∀ x ∈ I, 0 ≤ G x)
    (hd : ∀ x ∈ I, HasDerivAt G (D x) x)
    (he : ∀ x ∈ I, HasDerivAt D (E x) x)
    (ha : ContinuousOn A I) (hb : ContinuousOn B I)
    (hl : ∀ x ∈ I, E x ≤ A x * G x + B x * D x)
    {a b : ℝ} (haa : a ∈ I) (hbb : b ∈ I) (hab : a ≤ b) (h₀ : G a = 0) :
    G b = 0 := by
  have sub : Icc a b ⊆ I := Icc_subset_Ioo haa.1 hbb.2
  have hm : IsLocalMin G a :=
    Filter.eventually_of_mem (opened.mem_nhds haa) fun x hx => h₀.le.trans (hG x hx)
  have h₁ := hm.hasDerivAt_eq_zero (hd a haa)
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn (ha.mono sub)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hb.mono sub)
  let c := |L| + |M| + 1
  let V := fun x => B x + c
  have hc : ContinuousOn V I := hb.add continuousOn_const
  have hV (x) (hx : x ∈ Icc a b) : A x ≤ V x * c := by
    have hu := (le_abs_self (A x)).trans (by simpa using hL x hx : |A x| ≤ L)
    have hv := (neg_le_abs (B x)).trans (by simpa using hM x hx : |B x| ≤ M)
    have hw : 1 ≤ V x := by dsimp [V,c]; linarith [le_abs_self M,abs_nonneg L]
    exact (hu.trans ((le_abs_self L).trans (show |L| ≤ c by dsimp [c]; linarith [abs_nonneg M]))).trans
      (le_mul_of_one_le_left (by unfold c; positivity) hw)
  let W := fun x => exp (-(∫ t in a..x, V t))
  have hw (x) (hx : x ∈ Icc a b) : HasDerivAt W (-V x * W x) x := by
    have hs : uIcc a x ⊆ I := by rw [uIcc_of_le hx.1]; exact Icc_subset_Ioo haa.1 (sub hx).2
    simpa [W,mul_comm] using (intervalIntegral.integral_hasDerivAt_right
      (hc.mono hs).intervalIntegrable (hc.stronglyMeasurableAtFilter opened x (sub hx))
      (hc.continuousAt (opened.mem_nhds (sub hx)))).neg.exp
  have hw₁ := decreases hab (fun x hx => (hw x hx).mul
      ((he x (sub hx)).add ((hd x (sub hx)).const_mul c))) (by
    intro x hx
    have hu := mul_le_mul_of_nonneg_right (hV x hx) (hG x (sub hx))
    have hj : E x + c * D x ≤ V x * (D x + c * G x) := by
      have hh := hl x (sub hx)
      unfold V at *
      linarith
    have hp := mul_le_mul_of_nonneg_left hj (show 0 ≤ W x from (exp_pos _).le)
    simp only [Pi.add_apply]
    linarith)
  have hw₂ := decreases hab (fun x hx => (((hasDerivAt_id' x).const_mul c).exp.mul
    (hd x (sub hx)))) (by
    intro x hx
    have hh := hw₁ x hx
    simp only [Pi.mul_apply,Pi.add_apply] at hh
    rw [h₁,h₀,mul_zero,add_zero,mul_zero] at hh
    have hj := nonpos_of_mul_nonpos_right hh (show 0 < W x from exp_pos _)
    linarith [mul_nonpos_of_nonneg_of_nonpos (exp_pos (c*x)).le hj])
  have hh := hw₂ b (right_mem_Icc.mpr hab)
  simp only [Pi.mul_apply] at hh
  rw [h₀,mul_zero] at hh
  exact le_antisymm (nonpos_of_mul_nonpos_right hh (exp_pos _)) (hG b hbb)

end Latitude
end ParabolicCurvature
