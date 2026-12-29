import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Directional differentiation in a space-time chart -/
noncomputable section
open Filter Topology
open scoped ContDiff

namespace ParabolicCurvature.Evolution

variable {U V W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {n : ℕ} {a : U}

def D (v : U) (f : U → V) (x : U) := fderiv ℝ f x v

variable {f g : U → V} {s : U → ℝ} {F : V → W} {v u : U}

theorem D_congr (v : U) (he : f =ᶠ[𝓝 a] g) : D v f a = D v g a := by
  rw [D,D,he.fderiv_eq]

theorem regD (h : ContDiffAt ℝ ∞ f a) (v : U) : ContDiffAt ℝ ∞ (D v f) a :=
  (h.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

theorem diff (h : ContDiffAt ℝ ∞ f a) : DifferentiableAt ℝ f a := h.differentiableAt (by simp)

theorem nearby (h : ContDiffAt ℝ ∞ f a) : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ f x :=
  ((h.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono fun _ hh =>
    hh.differentiableAt one_ne_zero

theorem D_smul (v : U) (hs : DifferentiableAt ℝ s a) (hf : DifferentiableAt ℝ f a) :
    D v (fun x => s x • f x) a = s a • D v f a + D v s a • f a := by
  rw [D, fderiv_fun_smul hs hf]
  rfl

theorem D_mul {f : U → ℝ} (v : U) (hs : DifferentiableAt ℝ s a) (hf : DifferentiableAt ℝ f a) :
    D v (fun x => s x * f x) a = s a * D v f a + D v s a * f a :=
  D_smul v hs hf

theorem D_sum {g : Fin n → U → V} (v : U) (h : ∀ i, DifferentiableAt ℝ (g i) a) :
    D v (fun x => ∑ i, g i x) a = ∑ i, D v (g i) a := by
  rw [D,fderiv_fun_sum (fun i _ => h i)]
  exact map_sum (ContinuousLinearMap.apply ℝ V v) (fun i => fderiv ℝ (g i) a) _

theorem D_sub (v : U) (hf : DifferentiableAt ℝ f a) (hg : DifferentiableAt ℝ g a) :
    D v (fun x => f x - g x) a = D v f a - D v g a := by
  rw [D, fderiv_fun_sub hf hg]
  rfl

theorem D_comp (v : U) (hF : DifferentiableAt ℝ F (f a)) (hf : DifferentiableAt ℝ f a) :
    D v (F ∘ f) a = D (D v f a) F (f a) := by
  rw [D,fderiv_comp _ hF hf]
  rfl

theorem D_pair (B : V →L[ℝ] V →L[ℝ] ℝ) (v : U)
    (hf : DifferentiableAt ℝ f a) (hg : DifferentiableAt ℝ g a) :
    D v (fun x => B (f x) (g x)) a = B (f a) (D v g a) + B (D v f a) (g a) := by
  have hc := (B.hasFDerivAt.comp a hf.hasFDerivAt).clm_apply hg.hasFDerivAt
  erw [D,hc.fderiv]
  rfl

theorem DD (hf : ContDiffAt ℝ 2 f a) (u v : U) :
    D u (D v f) a = fderiv ℝ (fderiv ℝ f) a u v := by
  have hd := (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  unfold D
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp

theorem commute (hf : ContDiffAt ℝ ∞ f a) (u v : U) : D u (D v f) a = D v (D u f) a := by
  have h := hf.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  rw [DD h,DD h]
  exact hf.isSymmSndFDerivAt (by simp) |>.eq _ _

theorem DD_comp (u v : U) (hF : ContDiffAt ℝ ∞ F (f a)) (hf : ContDiffAt ℝ ∞ f a) :
    D u (D v (F ∘ f)) a = D (D u (D v f) a) F (f a) +
      fderiv ℝ (fderiv ℝ F) (f a) (D u f a) (D v f a) := by
  have he : D v (F ∘ f) =ᶠ[𝓝 a] fun y => fderiv ℝ F (f y) (D v f y) := by
    filter_upwards [nearby hf,hf.continuousAt.eventually (nearby hF)] with y hy hy'
    exact D_comp v hy' hy
  have hd := diff (hF.fderiv_right (m:=∞) (by simp))
  have h := (hd.hasFDerivAt.comp a (diff hf).hasFDerivAt).clm_apply (diff (regD hf v)).hasFDerivAt
  erw [D_congr u he,D,h.fderiv]
  rfl

theorem DD_pair (B : V →L[ℝ] V →L[ℝ] ℝ) (u v : U)
    (hf : ContDiffAt ℝ ∞ f a) (hg : ContDiffAt ℝ ∞ g a) :
    D u (D v (fun x => B (f x) (g x))) a =
      B (f a) (D u (D v g) a) + B (D u f a) (D v g a) +
      (B (D v f a) (D u g a) + B (D u (D v f) a) (g a)) := by
  have he : D v (fun x => B (f x) (g x)) =ᶠ[𝓝 a]
      fun y => B (f y) (D v g y) + B (D v f y) (g y) := by
    filter_upwards [nearby hf,nearby hg] with y hy hy'
    exact D_pair B v hy hy'
  have d₁ := ((B.differentiableAt.comp a (diff hf)).clm_apply (diff (regD hg v)))
  have d₂ := ((B.differentiableAt.comp a (diff (regD hf v))).clm_apply (diff hg))
  rw [D_congr u he]
  change D u (fun y => B (f y) (D v g y) + B (D v f y) (g y)) a = _
  have hsum {r t : U → ℝ} (hr : DifferentiableAt ℝ r a) (ht : DifferentiableAt ℝ t a) :
      D u (fun y => r y + t y) a = D u r a + D u t a := by
    rw [D,fderiv_fun_add hr ht]
    rfl
  erw [hsum d₁ d₂]
  exact congrArg₂ (· + ·) (D_pair B u (diff hf) (diff (regD hg v)))
    (D_pair B u (diff (regD hf v)) (diff hg))

end ParabolicCurvature.Evolution
