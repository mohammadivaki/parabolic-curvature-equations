import ParabolicCurvature.EvolutionUpper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The logarithmic test in Lemma 5.2 and Section 5.3 -/
noncomputable section

open Set Filter Topology

namespace ParabolicCurvature.Evolution

def alpha (δ z : ℝ) := -Real.log (z - δ)

theorem alpha_deriv {δ z : ℝ} (hz : δ < z) :
    deriv (alpha δ) z = -(z-δ)⁻¹ := by
  simpa only [one_div] using!
    (((hasDerivAt_id' z).sub_const δ).log (sub_pos.mpr hz).ne').neg.deriv

theorem equation_5_4 {δ z : ℝ} (hz : δ < z) :
    deriv (deriv (alpha δ)) z = (deriv (alpha δ) z)^2 ∧
    1 + deriv (alpha δ) z * z = -δ / (z-δ) ∧ -δ / (z-δ) = δ * deriv (alpha δ) z := by
  have hh : deriv (alpha δ) =ᶠ[𝓝 z] fun x => -(x-δ)⁻¹ :=
    (eventually_gt_nhds hz).mono (fun _ hx => alpha_deriv hx)
  have he := (((hasDerivAt_id' z).sub_const δ).inv (sub_pos.mpr hz).ne').neg.deriv
  rw [alpha_deriv hz,hh.deriv_eq]
  have h := sub_pos.mpr hz
  constructor
  · simpa only [neg_neg,neg_sq,inv_pow,one_div,neg_div] using! he
  constructor <;> field_simp
  ring

def logTest (δ B z : ℝ) := Real.log B + alpha δ z

theorem logTest_iff {δ A B y z : ℝ} (hA : 0 < A) (hB : 0 < B) (hy : δ < y) (hz : δ < z) :
    logTest δ A y ≤ logTest δ B z ↔ A / (y - δ) ≤ B / (z - δ) := by
  rw [← Real.log_le_log_iff (div_pos hA (sub_pos.mpr hy)) (div_pos hB (sub_pos.mpr hz)),
    Real.log_div hA.ne' (sub_pos.mpr hy).ne',Real.log_div hB.ne' (sub_pos.mpr hz).ne']
  rfl

theorem logTest_max_iff {M : Type} {δ : ℝ} {B z : M → ℝ} {x : M}
    (hB : ∀ y, 0 < B y) (hz : ∀ y, δ < z y) :
    IsMaxOn (fun y => logTest δ (B y) (z y)) univ x ↔
      IsMaxOn (fun y => B y / (z y - δ)) univ x :=
  ⟨fun hm y hy => (logTest_iff (hB y) (hB x) (hz y) (hz x)).mp (hm hy),
    fun hm y hy => (logTest_iff (hB y) (hB x) (hz y) (hz x)).mpr (hm hy)⟩

end ParabolicCurvature.Evolution
