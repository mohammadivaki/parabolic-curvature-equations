import ParabolicCurvature.Maximum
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

namespace Curvature

open scoped ContDiff

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
    {c : Chart n U V} {g h : U → ℝ} {a : U} {φ : ℝ → ℝ}

private theorem first_scalar (v : U) (hφ : DifferentiableAt ℝ φ (g a))
    (hg : DifferentiableAt ℝ g a) :
    D v (φ ∘ g) a = deriv φ (g a) * D v g a := by
  rw [D_comp v hφ hg, D, ← fderiv_apply_one_eq_deriv, mul_comm, ← smul_eq_mul,
    ← map_smul, smul_eq_mul, mul_one]

private theorem second_scalar (v : U) (hφ : ContDiffAt ℝ ∞ φ (g a))
    (hg : ContDiffAt ℝ ∞ g a) :
    D v (D v (φ ∘ g)) a =
      deriv φ (g a) * D v (D v g) a + deriv (deriv φ) (g a) * (D v g a)^2 := by
  have he : D v (φ ∘ g) =ᶠ[𝓝 a] fun y => (deriv φ ∘ g) y * D v g y := by
    filter_upwards [nearby hg, hg.continuousAt.eventually (nearby hφ)] with y hy hy'
    exact first_scalar v hy' hy
  have hd := diff (hφ.derivWithin (m:=∞) (by simp))
  rw [D_congr v he, D_mul v (hd.comp a (diff hg)) (diff (regD hg v)),
    first_scalar v hd (diff hg), Function.comp_apply, mul_assoc, sq]

private theorem first_add (v : U) (hg : DifferentiableAt ℝ g a)
    (hh : DifferentiableAt ℝ h a) :
    D v (fun y => g y + h y) a = D v g a + D v h a := by
  rw [D, fderiv_fun_add hg hh]
  rfl

private theorem second_add (v : U) (hg : ContDiffAt ℝ ∞ g a)
    (hh : ContDiffAt ℝ ∞ h a) :
    D v (D v (fun y => g y + h y)) a = D v (D v g) a + D v (D v h) a := by
  have he : D v (fun y => g y + h y) =ᶠ[𝓝 a] fun y => D v g y + D v h y := by
    filter_upwards [nearby hg, nearby hh] with y hy hy'
    exact first_add v hy hy'
  rw [D_congr v he, first_add v (diff (regD hg v)) (diff (regD hh v))]

/-- At the maximum of log B + α(ϑ′), the first derivative identity
and α″ = (α′)² from (5.4) cancel the two gradient squares. -/
theorem logarithmic_maximum (f : Curvature c) {δ : ℝ}
    (hp : 0 ≤ f.prime) (hw : ∀ i, 0 ≤ f.w i) (hg : ContDiffAt ℝ ∞ g c.z)
    (hh : ContDiffAt ℝ ∞ h c.z) (hb : 0 < g c.z) (hd : δ < h c.z)
    (hm : PastMax c (fun y => logTest δ (g y) (h y))) :
    (g c.z / (h c.z - δ)) * f.L h ≤ f.L g ∧
    ∀ i, D (c.e i) g c.z = (g c.z / (h c.z - δ)) * D (c.e i) h c.z := by
  have hl : ContDiffAt ℝ ∞ Real.log (g c.z) := Real.contDiffAt_log.mpr hb.ne'
  have ha : ContDiffAt ℝ ∞ (alpha δ) (h c.z) :=
    ((contDiffAt_id.sub contDiffAt_const).log (sub_pos.mpr hd).ne').neg
  have h₁ := hl.comp c.z hg
  have h₂ := ha.comp c.z hh
  let w := fun y => (Real.log ∘ g) y + (alpha δ ∘ h) y
  obtain ⟨hlw,hdw⟩ := f.maximum (g:=w) hp hw (h₁.add h₂) hm
  have dw (v : U) :
      D v w c.z = (g c.z)⁻¹ * D v g c.z + deriv (alpha δ) (h c.z) * D v h c.z := by
    dsimp only [w]
    rw [first_add v (diff h₁) (diff h₂),
      first_scalar v (diff hl) (diff hg), first_scalar v (diff ha) (diff hh), Real.deriv_log]
  have grad (i : Fin n) : (g c.z)⁻¹ * D (c.e i) g c.z =
      -(deriv (alpha δ) (h c.z) * D (c.e i) h c.z) := by
    rw [← add_eq_zero_iff_eq_neg, ← dw, hdw]
  have ddw (i : Fin n) :
      D (c.e i) (D (c.e i) w) c.z = (g c.z)⁻¹ * D (c.e i) (D (c.e i) g) c.z +
        deriv (alpha δ) (h c.z) * D (c.e i) (D (c.e i) h) c.z := by
    have hs := congrArg (fun x : ℝ => x^2) (grad i)
    simp only [neg_sq, mul_pow, inv_pow] at hs
    dsimp only [w]
    rw [second_add _ h₁ h₂, second_scalar _ hl hg, second_scalar _ ha hh,
      (equation_5_4 hd).1, Real.deriv_log, Real.deriv_log', deriv_inv, neg_mul, hs]
    ring
  have he : 0 ≤ (g c.z)⁻¹ * f.L g + deriv (alpha δ) (h c.z) * f.L h := by
    rw [L, dw] at hlw
    simp only [ddw, mul_add, Finset.sum_add_distrib, mul_left_comm (f.w _)] at hlw
    simp only [L, mul_sub, ← Finset.mul_sum] at hlw ⊢
    linarith only [hlw]
  rw [alpha_deriv hd] at he
  constructor
  · have hh' := mul_nonneg hb.le he
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul] at hh'
    rw [div_eq_mul_inv]
    linarith only [hh']
  intro i
  have hi := congrArg (fun x : ℝ => g c.z * x) (grad i)
  simpa only [alpha_deriv hd, neg_mul, neg_neg, div_eq_mul_inv, ← mul_assoc,
    mul_inv_cancel₀ hb.ne', one_mul] using hi

end Curvature

end ParabolicCurvature.Evolution
