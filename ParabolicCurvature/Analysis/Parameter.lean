module

public import ChristoffelMinkowski.ShortContraction
public import Mathlib.Analysis.Calculus.ImplicitContDiff

@[expose] public section
noncomputable section
open ChristoffelMinkowski.Short
open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature.Analysis
open Metric ChristoffelMinkowski.Short.Contraction
variable {E Y X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : E → Y} {z : E} {W : Y →L[ℝ] E} {K L R ε : ℝ}

/-! This is the parameter argument in RadiiFlow.SmoothParameter, with a
linear perturbation of the state induced by rotation of the full jet. -/

theorem perturbed_unique (h : Frozen F z W K L) (hr : Scales K L R ε)
    {u v : E} (hu : u ∈ closedBall z R) (hv : v ∈ closedBall z R)
    {q : E →L[ℝ] E} (hq : ‖q‖ < 1/2)
    (he : Contraction.residual F z W u - q u = Contraction.residual F z W v - q v) : u = v := by
  let D := fderiv ℝ F z
  have he' : u-v = (error F W D u - error F W D v) + q (u - v) := by
    rw [map_sub]
    unfold Contraction.residual at he
    unfold D
    linear_combination (norm := abel) he
  have hm := q.le_opNorm (u-v)
  have hh := (norm_add_le _ _).trans (add_le_add (h.error_lip hr hu hv)
    (hm.trans (mul_le_mul_of_nonneg_right hq.le (norm_nonneg _))))
  rw [← he'] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (u-v)]))

theorem smooth_parameter [CompleteSpace E] [CompleteSpace X] (h : Frozen F z W K L)
    (hr : Scales K L R ε) {x : X} {u g : X → E} {q : X → E →L[ℝ] E}
    (hu : ‖u x - z‖ < R) (hg : ContDiffAt ℝ ∞ g x)
    (hq : ContDiffAt ℝ ∞ q x) (h₀ : q x = 0)
    (he : ∀ᶠ y in 𝓝 x, u y ∈ closedBall z R ∧
      Contraction.residual F z W (u y) - q y (u y) = g y) : ContDiffAt ℝ ∞ u x := by
  let G := fun a : X × E => Contraction.residual F z W a.2 - q a.1 a.2 - g a.1
  let a := (x,u x)
  have hn : (∞:ℕ∞ω) ≠ 0 := by simp
  have hs : ContDiff ℝ ∞ (Contraction.residual F z W) :=
    contDiff_id.sub (W.contDiff.comp (h.smooth.sub (fderiv ℝ F z).contDiff))
  have hd : ContDiffAt ℝ ∞ G a :=
    ((hs.contDiffAt.comp a contDiffAt_snd).sub ((hq.comp a contDiffAt_fst).clm_apply
      contDiffAt_snd)).sub (hg.comp a contDiffAt_fst)
  let Q := W.comp (fderiv ℝ F (u x) - fderiv ℝ F z)
  have hQ : ‖Q‖ < 1 := (h.error_small hr he.self_of_nhds.1).trans_lt (by norm_num)
  let B := ContinuousLinearEquiv.ofUnit (Units.oneSub Q hQ)
  have hi : ((fderiv ℝ G a).comp (.inr ℝ X E)).IsInvertible := by
    have hc : HasFDerivAt (fun v => (x,v)) (ContinuousLinearMap.inr ℝ X E) (u x) :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have h₁ := (hd.differentiableAt hn).hasFDerivAt.comp (u x) hc
    have h₂ : HasFDerivAt (G ∘ (fun v => (x,v))) (B : E →L[ℝ] E) (u x) := by
      simp only [Function.comp_def,G,h₀,zero_apply,sub_zero]
      exact ((hasFDerivAt_id (u x)).sub (h.error_derivative _)).sub_const (g x)
    exact ⟨B,(h₁.unique h₂).symm⟩
  let v := hd.implicitFunction hn hi
  have hv : ContDiffAt ℝ ∞ v x := hd.contDiffAt_implicitFunction hn hi
  have hmem : v x ∈ ball z R := by
    rw [show v x = u x from hd.implicitFunction_apply_self hn hi,mem_ball,dist_eq_norm]
    exact hu
  have hsmall : ∀ᶠ y in 𝓝 x, ‖q y‖ < 1/2 :=
    hq.continuousAt.norm.eventually
      (gt_mem_nhds (by simp [h₀]))
  apply hv.congr_of_eventuallyEq
  filter_upwards [he,hsmall,hv.continuousAt.eventually (isOpen_ball.mem_nhds hmem),
    show ∀ᶠ y in 𝓝 x, G (y,v y) = G a from hd.eventually_apply_implicitFunction hn hi]
      with y hy hyq hym hy'
  apply perturbed_unique h hr hy.1 (ball_subset_closedBall hym) hyq
  have hzero : G a = 0 := sub_eq_zero.mpr he.self_of_nhds.2
  exact hy.2.trans (sub_eq_zero.mp (hy'.trans hzero)).symm

end ParabolicCurvature.Analysis
