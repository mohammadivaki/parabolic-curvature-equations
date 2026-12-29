import ParabolicCurvature.PowerHessian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Radial comparison on hyperbolic space for Theorem 3.16 -/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

namespace Hyperbolic
open Real

variable {u : ℝ → ℝ} {a b c r q : ℝ}

theorem comparison (h : ContDiff ℝ 2 u)
    (hu : ∀ t : ℝ, 0 ≤ t → deriv (deriv u) t ≤ u t) (hr : 0 ≤ r) :
    u r ≤ u 0 * cosh r + deriv u 0 * sinh r := by
  let W (t : ℝ) := deriv u t * cosh t - u t * sinh t
  have du := h.differentiable (by simp)
  have dv : Differentiable ℝ (deriv u) := fun _ =>
    (h.contDiffAt.derivWithin (m:=1) (by exact le_rfl)).differentiableAt (by simp)
  have hw (t : ℝ) : HasDerivAt W ((deriv (deriv u) t - u t)*cosh t) t := by
    convert ((dv t).hasDerivAt.mul (hasDerivAt_cosh t)).sub
      ((du t).hasDerivAt.mul (hasDerivAt_sinh t)) using 1
    ring
  have ha : AntitoneOn W (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun t _ => (hw t).continuousAt.continuousWithinAt)
      (fun t _ => (hw t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hw t).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hu t (interior_subset ht))) (cosh_pos t).le
  let v (t : ℝ) := (u t - deriv u 0 * sinh t) / cosh t
  have hv (t : ℝ) : HasDerivAt v ((W t - deriv u 0) / cosh t ^ 2) t := by
    convert ((du t).hasDerivAt.sub ((hasDerivAt_sinh t).const_mul (deriv u 0))).div
      (hasDerivAt_cosh t) (cosh_pos t).ne' using 1
    congr 1
    simp only [W,Pi.sub_apply]
    linear_combination deriv u 0 * cosh_sq_sub_sinh_sq t
  have hb : AntitoneOn v (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun t _ => (hv t).continuousAt.continuousWithinAt)
      (fun t _ => (hv t).differentiableAt.differentiableWithinAt)
    intro t ht
    have hh := ha (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (interior_subset ht) (mem_Ici.mp (interior_subset ht))
    rw [show W 0 = deriv u 0 by simp [W]] at hh
    rw [(hv t).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) (sq_nonneg _)
  have hh := hb (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (mem_Ici.mpr hr) hr
  rw [show v 0 = u 0 by simp [v]] at hh
  exact sub_le_iff_le_add.mp ((div_le_iff₀ (cosh_pos r)).mp hh)

theorem uniform_growth {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
    {ψ : ι → ℝ → ℝ} (h : ∀ i, ContDiff ℝ 2 (ψ i))
    (h₁ : Continuous (fun i => ψ i 0)) (h₂ : Continuous (fun i => deriv (ψ i) 0))
    (hψ : ∀ i, ∀ t : ℝ, 0 ≤ t → deriv (deriv (ψ i)) t ≤ ψ i t) :
    ∃ B : ℝ, 0 < B ∧ ∀ i, ∀ t : ℝ, 0 ≤ t → ψ i t ≤ B * cosh t := by
  obtain ⟨A,hA⟩ := isCompact_univ.exists_bound_of_continuousOn h₁.continuousOn
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn h₂.continuousOn
  refine ⟨|A|+|C|+1,by positivity,?_⟩
  intro i t ht
  have h₀ : ψ i 0 ≤ |A| := (le_abs_self _).trans ((hA i trivial).trans (le_abs_self _))
  have hd : deriv (ψ i) 0 ≤ |C| := (le_abs_self _).trans ((hC i trivial).trans (le_abs_self _))
  refine (comparison (h i) (hψ i) ht).trans ?_
  rw [add_mul,add_mul,one_mul]
  have hc := cosh_pos t
  exact (add_le_add (mul_le_mul_of_nonneg_right h₀ hc.le)
    (mul_le_mul hd (sinh_lt_cosh t).le (sinh_nonneg_iff.mpr ht) (abs_nonneg _))).trans
      (le_add_of_nonneg_right hc.le)

end Hyperbolic

end ParabolicCurvature
