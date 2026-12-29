import ParabolicCurvature.Gradient
import ParabolicCurvature.Compare
import ParabolicCurvature.CompactRegion
import ParabolicCurvature.CurvatureParabolic

/-! # The height and gradient bounds for the support equation -/
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open scoped RealInnerProductSpace
namespace Analysis

variable {n : ℕ} {a b T : ℝ} {F : (Fin n → ℝ) → ℝ} {f : PrescribedData n}
    {G : Point n → ℝ} {Ω : Set (Point n)} {s : Ambient n → ℝ}
    {L : Law} {u : ℝ → Ambient n → ℝ}

structure Barriers (f : PrescribedData n) (a b : ℝ) : Prop where
  inner : 0 < a
  order : a < b
  lower : ∀ x : Directions n, n/a ≤ f (a,a • x.val,x.val)
  upper : ∀ x : Directions n, 0 < f (b,b • x.val,x.val) ∧ f (b,b • x.val,x.val) ≤ n/b

structure ExtendedSpeed (L : Law) (F : (Fin n → ℝ) → ℝ) (f : PrescribedData n)
    (G : Point n → ℝ) (Ω : Set (Point n)) : Prop where
  contains : ContainsStrict Ω
  domain : IsOpen Ω
  smooth : ContDiffOn ℝ ∞ G Ω
  spectral : SpectralRepresents L F f G Ω

theorem upper_sign (R : Represents L F f G Ω) (hF : Assumption31i F) (hb : 0 < b)
    (hi : ∀ x : Directions n, data (fun _ => b) x.val ∈ Ω)
    (hu : ∀ x : Directions n, 0 < f (b,b • x.val,x.val) ∧ f (b,b • x.val,x.val) ≤ n/b)
    (x : Directions n) : G (data (fun _ => b) x.val) ≤ 0 := by
  rw [R.value _ (hi x) _ (constant_radii hb x), constant_position, umbilic hF hb]
  cases L with
  | reciprocal => exact sub_nonpos.mpr (inv_anti₀ (hu x).1 (hu x).2)
  | direct => exact sub_nonpos.mpr (hu x).2

/-- In Gauss coordinates the inner barrier lies on the inner side of
every supporting plane. Hence v ≤ |X|/a. The inequality s ≤ |X| gives
1 ≤ v, and the outer barrier gives |X| ≤ b. -/
theorem first_order_flat {M : WeakLimit.Support (Ambient n) n} (hm : M.Strict)
    (ha : 0 < a) (up : ∀ y : Directions n, M.s y.val ≤ b) (x : Directions n)
    (low : a ≤ M.s x.val) :
    let w := ‖M.gauss x.val‖
    let v := w / M.s x.val
    v + v⁻¹ ≤ 2*(b/a) ∧ M.s x.val ∈ Icc a b ∧ w ∈ Icc a b := by
  obtain ⟨h₁,h₂⟩ := position_range hm up x
  have hw : ‖M.gauss x.val‖ ∈ Icc a b := ⟨low.trans h₁,h₂⟩
  have hp := ha.trans_le low
  have hv : 1 ≤ ‖M.gauss x.val‖ / M.s x.val := (one_le_div hp).mpr h₁
  have hi := (inv_le_one_of_one_le₀ hv).trans ((one_le_div (hp.trans_le h₁)).mpr h₂)
  obtain ⟨hV,hS⟩ := lemma_5_1_i_weighted ha hw hp
    (div_le_div_of_nonneg_left (norm_nonneg _) ha low) hi
  exact ⟨hV,hS,hw⟩

theorem height_bounds (E : ExtendedSpeed L F f G Ω) (hF : Assumption31i F)
    (B : Barriers f a b) (H : Flow G Ω (Icc 0 T) u) (h₀ : u 0 = fun _ => a)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : Directions n) :
    u t x.val ∈ Icc a b ∧ ‖position (data (u t) x.val)‖ ∈ Icc a b := by
  have he := E.spectral.parabolic hF E.domain E.smooth
  have R := E.spectral.represents
  have strict (r) (hr : r ∈ Icc 0 T) (y : Directions n) :=
    R.strict _ (H.smooth hr) y (H.eqn r hr y).1
  have hl (c : ℝ) (hc : 0 < c) (r) (hr : r ∈ Icc 0 T) :
      Linked Ω (u r) (fun _ => c) :=
    strict_linked E.contains (strict r hr) (fun y =>
      R.strict _ (fun _ => contDiffAt_const) y (ball_mem E.contains hc y))
  have hi := initial_sign R hF B.inner (ball_mem E.contains B.inner) B.lower
  have hb := B.inner.trans B.order
  have hu := upper_sign R hF hb (ball_mem E.contains hb) B.upper
  have low : a ≤ u t x.val := by
    have hh := compare_constant H E.domain E.smooth he (hl _ B.inner) (α:=-1)
      (by simp [h₀]) (by simpa using hi) ⟨t,ht⟩ x
    simpa using hh
  have up (y : Directions n) : u t y.val ≤ b := by
    have hh := compare_constant H E.domain E.smooth he (hl _ hb) (α:=1)
      (by simp [h₀,B.order.le]) (by simpa using hu) ⟨t,ht⟩ y
    simpa using hh
  obtain ⟨M,hM,hm⟩ := support_model (H.smooth ht) (strict t ht)
  rw [← hM,data_position]
  rw [← hM] at low up
  exact (first_order_flat hm B.inner up x low).2

end Analysis
end ParabolicCurvature
