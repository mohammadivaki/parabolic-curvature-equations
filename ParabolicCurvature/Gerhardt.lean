import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The estimates of Gerhardt [27, Theorems 2.7.10 and 2.7.11] in warped products

We use the induced metric and orthonormal principal directions. In the
Riemannian case we maximize log v minus a multiple of the height. In the
Lorentzian case we maximize the length of the intrinsic gradient times
an exponential of the height. Squaring the latter quantity avoids taking
the logarithm at zeros. Our normal in de Sitter space is future directed.
-/
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

open Real

/-- Here w = ϑ(r), H = ϑ′/ϑ, y = s/ϑ = 1/v and pᵢ = ∇ᵢr. The derivative
of s is the support identity of Section 4 in the principal directions. -/
structure WarpedGraph (M : Type*) [TopologicalSpace M] (n : ℕ) (σ : ℝ) where
  r : M → ℝ
  w : M → ℝ
  H : M → ℝ
  s : M → ℝ
  p : M → Fin n → ℝ
  κ : M → Fin n → ℝ
  curve : M → Fin n → ℝ → M
  cr : Continuous r
  cw : Continuous w
  cs : Continuous s
  pw : ∀ x, 0 < w x
  ps : ∀ x, 0 < s x
  convex : ∀ x i, 0 ≤ κ x i
  center : ∀ x i, curve x i 0 = x
  radial : ∀ x i, HasDerivAt (fun t => r (curve x i t)) (p x i) 0
  warp : ∀ x i, HasDerivAt (fun t => w (curve x i t)) (w x * H x * p x i) 0
  support : ∀ x i, HasDerivAt (fun t => s (curve x i t)) (w x * κ x i * p x i) 0
  metric : ∀ x, (s x / w x)^2 = 1 - σ * ∑ i, p x i ^ 2

namespace WarpedGraph
variable {M : Type*} [TopologicalSpace M] {n : ℕ} {σ a b R : ℝ}
    (S : WarpedGraph M n σ)

def y (x : M) := S.s x / S.w x

theorem positive (x : M) : 0 < S.y x := div_pos (S.ps x) (S.pw x)

theorem continuous_y : Continuous S.y := S.cs.div S.cw fun x => (S.pw x).ne'

theorem derivative (x : M) (i : Fin n) :
    HasDerivAt (fun t => S.y (S.curve x i t))
      ((S.κ x i - S.y x * S.H x) * S.p x i) 0 := by
  have hh := (S.support x i).div (S.warp x i) (by rw [S.center]; exact (S.pw x).ne')
  convert hh using 1
  · rfl
  rw [S.center]
  unfold y
  have hw := S.pw x
  field_simp

theorem stationary (x : M) (hp : ∀ i, S.p x i = 0) : S.y x = 1 := by
  have hh : (S.y x)^2 = 1 := by simpa [hp,y] using S.metric x
  nlinarith [S.positive x]

variable [CompactSpace M]

theorem riemannian (S : WarpedGraph M n 1) (hr : ∀ x, S.r x ∈ Icc a b)
    (hR : 0 < R) (hH : ∀ x, S.H x ≤ R) (x : M) :
    1 ≤ (S.y x)⁻¹ ∧ (S.y x)⁻¹ ≤ exp ((R+1)*(b-a)) := by
  let f := fun z => -log (S.y z) - (R+1) * S.r z
  have hc : Continuous f :=
    (S.continuous_y.log (fun z => (S.positive z).ne')).neg.sub (continuous_const.mul S.cr)
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn (show (univ : Set M).Nonempty from
    ⟨x,trivial⟩) hc.continuousOn
  have hp (i) : S.p z i = 0 := by
    have hm : IsLocalMax (fun t => f (S.curve z i t)) 0 := by
      exact Eventually.of_forall fun t => by
        change f (S.curve z i t) ≤ f (S.curve z i 0)
        rw [S.center]
        exact hz trivial
    have hd := ((S.derivative z i).log (by rw [S.center]; exact (S.positive z).ne')).neg.sub
      ((S.radial z i).const_mul (R+1))
    have h := hm.hasDerivAt_eq_zero hd
    rw [S.center] at h
    have hy := S.positive z
    field_simp at h
    have hn : 0 < S.κ z i + (R+1-S.H z)*S.y z :=
      add_pos_of_nonneg_of_pos (S.convex z i) (mul_pos (by linarith [hH z]) hy)
    apply (mul_eq_zero.mp (show (S.κ z i + (R+1-S.H z)*S.y z) * S.p z i = 0 by
      linarith only [h])).resolve_left hn.ne'
  have hy := S.positive x
  constructor
  · have hh := S.metric x
    change S.y x ^ 2 = _ at hh
    rw [one_le_inv₀ hy]
    nlinarith [Finset.sum_nonneg (s:=Finset.univ) (fun i _ => sq_nonneg (S.p x i))]
  · have hh : f x ≤ f z := hz trivial
    simp only [f,S.stationary z hp,log_one] at hh
    rw [← log_le_iff_le_exp (inv_pos.mpr hy),log_inv]
    nlinarith [(hr x).2,(hr z).1]

theorem lorentzian (S : WarpedGraph M n (-1)) (hr : ∀ x, S.r x ∈ Icc a b)
    (hR : 0 < R) (hH : ∀ x, S.H x ≤ R) (x : M) :
    1 ≤ S.y x ∧ S.y x ≤ 1 + exp (4*R*(b-a)) := by
  let f := fun z => ((S.y z)^2 - 1) * exp (4*R*S.r z)
  have hc : Continuous f :=
    ((S.continuous_y.pow 2).sub continuous_const).mul (Real.continuous_exp.comp (continuous_const.mul S.cr))
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn (show (univ : Set M).Nonempty from
    ⟨x,trivial⟩) hc.continuousOn
  have hb : (S.y z)^2 ≤ 2 := by
    by_contra! h
    have hp (i) : S.p z i = 0 := by
      have hm : IsLocalMax (fun t => f (S.curve z i t)) 0 := by
        exact Eventually.of_forall fun t => by
          change f (S.curve z i t) ≤ f (S.curve z i 0)
          rw [S.center]
          exact hz trivial
      have hd := (((S.derivative z i).pow 2).sub_const 1).mul
        (((S.radial z i).const_mul (4*R)).exp)
      have hd' := hm.hasDerivAt_eq_zero hd
      simp only [S.center,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one] at hd'
      have hn : 0 < S.y z * S.κ z i + (2*R-S.H z)*(S.y z)^2 - 2*R := by
        have h₀ := mul_nonneg (S.positive z).le (S.convex z i)
        nlinarith [mul_pos hR (sub_pos.mpr h),
          mul_nonneg (sub_nonneg.mpr (hH z)) (sq_nonneg (S.y z))]
      have he : (2 * exp (4*R*S.r z) * (S.y z*S.κ z i +
          (2*R-S.H z)*(S.y z)^2 - 2*R)) * S.p z i = 0 := by
        linarith only [hd']
      exact (mul_eq_zero.mp he).resolve_left (mul_pos (by positivity) hn).ne'
    rw [S.stationary z hp] at h
    norm_num at h
  have hy : 1 ≤ S.y x := by
    have hh := S.metric x
    change S.y x ^ 2 = _ at hh
    nlinarith [S.positive x,Finset.sum_nonneg (s:=Finset.univ) (fun i _ => sq_nonneg (S.p x i))]
  have hh : f x ≤ f z := hz trivial
  have h₁ : (S.y x)^2 - 1 ≤ exp (4*R*(b-a)) := by
    apply le_of_mul_le_mul_right _ (exp_pos (4*R*S.r x))
    refine hh.trans ?_
    unfold f
    rw [← exp_add]
    refine le_trans (mul_le_of_le_one_left (exp_pos _).le (by linarith)) (exp_le_exp.mpr ?_)
    nlinarith [(hr z).2,(hr x).1]
  exact ⟨hy,by nlinarith⟩

end WarpedGraph
end ParabolicCurvature
