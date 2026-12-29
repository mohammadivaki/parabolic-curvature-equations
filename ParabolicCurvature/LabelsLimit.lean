module

public import ParabolicCurvature.Labels
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Convergence of the trajectories

The derivative of the squared distance to the origin controls the
length of each trajectory, by the positive lower bound for the support. -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis

open LabelFlow Continuation Space

variable {n : ℕ} {F : Point n → ℝ} {Ω : Set (Point n)} {s u : ℝ → Ambient n → ℝ}
    {I : Set ℝ} {T t : ℝ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000


open MeasureTheory

namespace NormalMotion

theorem support_value (P : NormalMotion F I u) (ht : t ∈ I) (y : Directions n) :
    ⟪P.X t y.val,(P.ν t y).val⟫ = u t (P.ν t y).val := by
  rw [P.position t ht,gauss_inner]

theorem derivative (P : NormalMotion F I u) (ht : t ∈ I) (y : Directions n) :
    dt P.X t y.val = F (data (u t) (P.ν t y).val) • (P.ν t y).val :=
  (has_dt ((P.smooth t ht y).differentiableAt (by simp))).unique (P.velocity t ht y)

variable (P : NormalMotion F (Ici 0) u) {a b : ℝ} (ha : 0 < a)
    (hl : ∀ t ∈ Ici 0, ∀ x : Directions n, a ≤ u t x.val)
    (hb : ∀ t ∈ Ici 0, ∀ y : Directions n, ‖P.X t y.val‖ ≤ b)
    (hf : ∀ t ∈ Ici 0, ∀ x : Directions n, 0 ≤ F (data (u t) x.val))

include ha hl hb hf

theorem finite_length (y : Directions n) :
    IntegrableOn (fun t => dt P.X t y.val) (Ioi 0) := by
  let g := fun t => -‖P.X t y.val‖^2
  let d := fun t => -(2 * ⟪P.X t y.val,dt P.X t y.val⟫)
  have hd (t) (ht : t ∈ Ici 0) : HasDerivAt g (d t) t :=
    (has_dt ((P.smooth t ht y).differentiableAt (by simp))).norm_sq.neg
  have h (t) (ht : t ∈ Ici 0) : 2*a * ‖dt P.X t y.val‖ ≤ -d t := by
    unfold d
    rw [neg_neg,P.derivative ht,norm_smul,norm_eq_of_mem_sphere,mul_one,real_inner_smul_right,
      Real.norm_eq_abs,abs_of_nonneg (hf _ ht _),P.support_value ht,mul_assoc,mul_comm a]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hl _ ht _) (hf _ ht _))
      (by norm_num)
  have hn (t) (ht : 0 < t) : d t ≤ 0 := neg_nonneg.mp
    ((mul_nonneg (by positivity) (norm_nonneg _)).trans (h t ht.le))
  obtain ⟨c,hc⟩ := energy_has_limit (fun t ht => hd t ht.le) hn ⟨-b^2,by
    rintro _ ⟨t,ht,rfl⟩
    exact neg_le_neg (pow_le_pow_left₀ (norm_nonneg _) (hb _ (le_of_lt ht) _) 2)⟩
  have hi := integrableOn_Ioi_deriv_of_nonpos (hd 0 le_rfl).continuousAt.continuousWithinAt
    (fun t ht => hd t (le_of_lt ht)) hn hc
  have hcont : ContinuousOn (fun t => dt P.X t y.val) (Ioi 0) := by
    intro t ht
    exact ((smooth_dt (P.smooth t (le_of_lt ht) y)).continuousAt.comp
      (f:=fun r => (r,y.val)) (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt
  refine (hi.neg.const_mul (2*a)⁻¹).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  exact (le_inv_mul_iff₀ (by positivity : 0 < 2*a)).mpr (h t (le_of_lt ht))

theorem convergence (y : Directions n) : ∃ z, Tendsto (fun t => P.X t y.val) atTop (𝓝 z) :=
  ⟨_,tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (fun t ht => has_dt ((P.smooth t (le_of_lt ht) y).differentiableAt (by simp)))
    (P.finite_length ha hl hb hf y)⟩

end NormalMotion

end ParabolicCurvature.Analysis
