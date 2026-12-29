import ParabolicCurvature.SpectralLocal
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Smooth functions of arbitrary symmetric polynomials -/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

variable {n : ℕ} {x y : Fin n → ℝ} {F : (Fin n → ℝ) → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000


open MvPolynomial

namespace Elementary

theorem polynomial_symmetric {p : MvPolynomial (Fin n) ℝ}
    (h : ∀ x ∈ gammaPlus n, ∀ σ : Equiv.Perm (Fin n), eval (x ∘ σ) p = eval x p) :
    p.IsSymmetric := by
  intro σ
  apply MvPolynomial.funext_set (fun _ ↦ Ioi (0 : ℝ)) (fun _ ↦ Set.Ioi_infinite _)
  intro x hx
  rw [eval_rename]
  exact h x (fun i ↦ hx i (Set.mem_univ _)) σ

theorem polynomial_smooth (p : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ ∞ (fun x : Fin n → ℝ ↦ eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,eval_X]; exact hp.mul (contDiff_apply ℝ _ i)

/-- The polynomial factorization is algebraic, including at the
discriminant. It requires symmetry only on the positive cone. -/
theorem polynomial_factorization {p : MvPolynomial (Fin n) ℝ}
    (hp : ∀ x ∈ gammaPlus n, ∀ σ : Equiv.Perm (Fin n), eval (x ∘ σ) p = eval x p) :
    ∃ q : MvPolynomial (Fin n) ℝ, ∀ x : Fin n → ℝ, eval (elementaryInvariants x) q = eval x p := by
  obtain ⟨q,hq⟩ := esymmAlgHom_surjective ℝ (Fintype.card_fin n).le
    ⟨p,polynomial_symmetric hp⟩
  refine ⟨q,fun x ↦ ?_⟩
  have he : (fun i : Fin n ↦ aeval x (esymm (Fin n) ℝ (i.val+1))) = elementaryInvariants x := by
    funext i
    simp [esymm,elementaryInvariants,ChristoffelMinkowski.pk]
  have hs : (esymmAlgHom (Fin n) ℝ n q).val = p := congrArg Subtype.val hq
  rw [← hs,esymmAlgHom_apply,← aeval_eq_eval x,← AlgHom.comp_apply,comp_aeval,he,aeval_eq_eval]

variable {m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ)

def joint (x : Fin n → ℝ) : Fin m → ℝ := fun i ↦ eval x (p i)

theorem joint_smooth : ContDiff ℝ ∞ (joint p) :=
  contDiff_pi.mpr fun i ↦ polynomial_smooth (p i)

theorem joint_factorization
    (hp : ∀ x ∈ gammaPlus n, ∀ σ : Equiv.Perm (Fin n), joint p (x ∘ σ) = joint p x) :
    ∃ q : Fin m → MvPolynomial (Fin n) ℝ, ∀ x, joint q (elementaryInvariants x) = joint p x := by
  choose q hq using fun i ↦ polynomial_factorization (p:=p i)
    (fun x hx σ ↦ congrFun (hp x hx σ) i)
  exact ⟨q,fun x ↦ funext fun i ↦ hq i x⟩

end Elementary

open Elementary

/-- Smooth compositions with arbitrary polynomial invariants give both
the mixed matrix speed and the support function operator. -/
theorem HasSpectralLift.of_polynomials {m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ)
    (hp : ∀ x ∈ gammaPlus n, ∀ σ : Equiv.Perm (Fin n), joint p (x ∘ σ) = joint p x)
    (f : (Fin m → ℝ) → ℝ)
    (hs : ∀ x ∈ gammaPlus n, ContDiffAt ℝ ∞ f (joint p x))
    (he : ∀ x ∈ gammaPlus n, f (joint p x) = F x) : HasSpectralLift F := by
  obtain ⟨q,hq⟩ := joint_factorization p hp
  refine ⟨f ∘ joint q,fun x hx ↦ ⟨?_,?_⟩⟩
  · exact (show ContDiffAt ℝ ∞ f (joint q (elementaryInvariants x)) by
      rw [hq]; exact hs _ hx).comp _ (joint_smooth q).contDiffAt
  rw [Function.comp_apply,hq,he _ hx]

/-- Local formulas may involve different polynomial invariants at
different repeated spectra. No formula is needed at simple spectra. -/
theorem HasSpectralLift.of_collision_polynomials (hF : Assumption31i F)
    (h : ∀ x ∈ gammaPlus n, sigma n x = 1 → ¬ Function.Injective x →
      ∃ (m : ℕ) (p : Fin m → MvPolynomial (Fin n) ℝ) (f : (Fin m → ℝ) → ℝ),
        (∀ y ∈ gammaPlus n, ∀ σ : Equiv.Perm (Fin n), joint p (y ∘ σ) = joint p y) ∧
        (∀ᶠ u in 𝓝 (joint p x), ContDiffAt ℝ ∞ f u) ∧
        ∀ᶠ y in 𝓝 x, sigma n y = 1 → f (joint p y) = F y) : HasSpectralLift F := by
  apply HasCollisionLift.spectralLift _ hF
  intro x hx hu hj
  obtain ⟨m,p,f,hp,hs,he⟩ := h x hx hu hj
  obtain ⟨q,hq⟩ := joint_factorization p hp
  refine ⟨f ∘ joint q,?_,?_⟩
  · rw [← hq] at hs
    exact (((joint_smooth q).continuous.tendsto _).eventually hs).mono fun u hz ↦
      hz.comp u (joint_smooth q).contDiffAt
  filter_upwards [he] with y hy
  rw [Function.comp_apply,hq]
  exact hy

end ParabolicCurvature
