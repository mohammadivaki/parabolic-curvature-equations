import ParabolicCurvature.SpectralVieta
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Smooth coordinates near a simple positive spectrum -/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

variable {n : ℕ} {x y : Fin n → ℝ} {F : (Fin n → ℝ) → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000


/-- A smooth representative in the elementary invariants, locally at x.
The equation is imposed on the principal curvatures near x. -/
def LocalSpectralLift (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Prop :=
  ∃ g : (Fin n → ℝ) → ℝ, (∀ᶠ z in 𝓝 (elementaryInvariants x), ContDiffAt ℝ ∞ g z) ∧
    ∀ᶠ y in 𝓝 x, g (elementaryInvariants y) = F y

namespace Elementary

open Finset

theorem analytic (n : ℕ) : ContDiff ℝ ω (elementaryInvariants (n:=n)) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  unfold elementaryInvariants ChristoffelMinkowski.pk
  exact ContDiff.sum fun _ _ ↦ contDiff_prod fun j _ ↦ contDiff_apply ℝ _ j

theorem product_derivative {v : Fin n → ℝ}
    (hv : fderiv ℝ elementaryInvariants x v = 0) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ ∏ j, ((x + r • v) j - t)) 0 0 := by
  have hh : HasDerivAt (fun r : ℝ ↦ elementaryInvariants (x + r • v)) 0 0 :=
    hv ▸ ((analytic n).differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v
  have hg (p : ℕ) (hp : p ≤ n) : HasDerivAt (fun r : ℝ ↦ sigma p (x+r • v)) 0 0 := by
    cases p with
    | zero => simpa [sigma] using hasDerivAt_const (0:ℝ) (1:ℝ)
    | succ p => exact hasDerivAt_pi.mp hh ⟨p,hp⟩
  have he (p : ℕ) (hp : p ∈ Finset.range (n+1)) :
      HasDerivAt (fun r : ℝ ↦ sigma p (x + r • v) * (-t)^(n-p)) 0 0 := by
    simpa only [zero_mul] using (hg p (Nat.le_of_lt_succ (mem_range.mp hp))).mul_const ((-t)^(n-p))
  simp_rw [product]
  simpa only [Finset.sum_const_zero] using HasDerivAt.fun_sum he

theorem derivative_injective (hx : Function.Injective x) :
    Function.Injective (fderiv ℝ elementaryInvariants x) := by
  apply (LinearMap.ker_eq_bot (f:=(fderiv ℝ elementaryInvariants x).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  funext i
  have he := product_derivative hv (x i)
  simp_rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at he
  let f (r : ℝ) := ∏ j ∈ univ.erase i, ((x + r • v) j - x i)
  have hc : DifferentiableAt ℝ f 0 := by unfold f; fun_prop
  have hd : HasDerivAt (fun r : ℝ ↦ (x + r • v) i - x i) (v i) 0 := by
    simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul] using
      ((((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (x i)).sub_const (x i))
  have hm := (hd.fun_mul hc.hasDerivAt).unique he
  have hn : (∏ j ∈ univ.erase i, (x j - x i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr (fun h ↦
      (Finset.mem_erase.mp hj).1 (hx h))
  simp only [zero_smul,add_zero,sub_self,zero_mul,f] at hm
  exact (mul_eq_zero.mp hm).resolve_right hn

theorem local_of_simple (hx : Function.Injective x) (hκ : x ∈ gammaPlus n)
    (hF : Assumption31i F) : LocalSpectralLift F x := by
  let L := (fderiv ℝ elementaryInvariants x).toLinearMap
  have hj : Function.Injective L := derivative_injective hx
  let e := (LinearEquiv.ofBijective L ⟨hj,LinearMap.injective_iff_surjective.mp hj⟩
    ).toContinuousLinearEquiv
  have hd : HasFDerivAt elementaryInvariants (e : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) x :=
    ((analytic n).differentiable (by simp) x).hasFDerivAt
  have hs := (analytic n).contDiffAt (x:=x)
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let f := hs.localInverse hd hn
  have hf : ContDiffAt ℝ ω f (elementaryInvariants x) := hs.to_localInverse hd hn
  have he : f (elementaryInvariants x) = x := hs.localInverse_apply_image hd hn
  have ht : Tendsto f (𝓝 (elementaryInvariants x)) (𝓝 x) := by simpa only [he] using hf.continuousAt.tendsto
  refine ⟨F ∘ f,?_,?_⟩
  · filter_upwards [ht.eventually ((gammaPlus_open n).eventually_mem hκ),
      hf.eventually (by simp)] with z hz h
    exact (hF.smooth _ hz).comp z (h.of_le (by simp))
  have h₀ : ∀ᶠ y in 𝓝 x, f (elementaryInvariants y) = y :=
    (hs.hasStrictFDerivAt hd hn).eventually_left_inverse
  exact h₀.mono fun _ hy ↦ congrArg F hy

end Elementary

end ParabolicCurvature
