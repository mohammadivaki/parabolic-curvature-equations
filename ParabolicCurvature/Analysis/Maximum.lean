module

public import ParabolicCurvature.Analysis.Ellipticity
public import ChristoffelMinkowski.LabelFlowResponse
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # The maximum principle for a general linearization on the sphere -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime

namespace ParabolicCurvature.Analysis

variable {α : ℝ≥0} {T : ℝ} {n : ℕ} {l M : ℝ} {hT : 0 < T}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite


variable {u : Directions n} {f g : Ambient n → ℝ} {a : ℝ} {D : Ambient n → Rate n}

theorem delta_sub {x : Ambient n} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    delta (fun y => f y - g y) x = delta f x - delta g x := by
  apply eq_sub_iff_add_eq.mpr
  rw [← delta_add (hf.sub hg) hg]
  simp only [sub_add_cancel]

theorem projected_inner (x a b : Ambient n) :
    ⟪a,projection x b⟫ = ⟪projection x a,b⟫ := by
  simp only [projection_apply,Newton.project,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm x a,mul_comm]

theorem slope_zero (hf : ContDiffAt ℝ 2 f u.val)
    (hm : ∀ y : Directions n, a * f y.val ≤ a * f u.val) : a • slope f u.val = 0 := by
  have hn := Newton.project_normal (norm_eq_of_mem_sphere u) (raiseL n (fderiv ℝ f u.val))
  let p := slope f u.val
  change ⟪u.val,p⟫ = 0 at hn
  by_cases hp : p = 0
  · exact (congrArg (a • ·) hp).trans (smul_zero _)
  let v : Directions n := ⟨‖p‖⁻¹ • p,by simp [norm_smul,hp]⟩
  have ho : ⟪u.val,v.val⟫ = 0 := by simp [v,real_inner_smul_right,hn]
  let c := fun t => (Homotopy.circle u v ho t).val
  have hc : HasDerivAt c v.val 0 := by
    simpa [c,Homotopy.circle] using! (((Real.hasDerivAt_cos 0).smul_const u.val).add
      ((Real.hasDerivAt_sin 0).smul_const v.val))
  have hc₀ : c 0 = u.val := by simp [c,Homotopy.circle]
  have hmax : IsLocalMax (fun t => a * f (c t)) 0 :=
    Filter.Eventually.of_forall fun t => by dsimp only; rw [hc₀]; exact hm (Homotopy.circle u v ho t)
  have hd : DifferentiableAt ℝ f (c 0) := by rw [hc₀]; exact hf.differentiableAt (by decide)
  have h := hmax.hasDerivAt_eq_zero ((hd.hasFDerivAt.comp_hasDerivAt 0 hc).const_mul a)
  have he : fderiv ℝ f u.val v.val = ⟪v.val,p⟫ := by
    unfold p slope
    rw [projected_inner,projection_apply,Newton.project,ho,zero_smul,sub_zero,raiseL_apply,
      Newton.raise_inner]
  simp only [hc₀,he,v,real_inner_smul_left,real_inner_self_eq_norm_sq] at h
  have h₀ := (mul_eq_zero.mp h).resolve_right (by positivity)
  rw [h₀,zero_smul]

theorem delta_congr (hf : ContDiffAt ℝ 2 f u.val) (hg : ContDiffAt ℝ 2 g u.val)
    (he : ∀ v : Directions n, f v.val = g v.val) :
    delta f u.val = delta g u.val := by
  apply Prod.ext (LabelFlow.variation_congr hf hg he)
  have h := slope_zero (a:=1) (hf.sub hg) (fun y => by rw [he y,he u,sub_self,sub_self])
  rw [one_smul] at h
  exact sub_eq_zero.mp ((congrArg Prod.snd (delta_sub hf hg)).symm.trans h)

def inject (n : ℕ) : Endomorphism n →L[ℝ] Point n :=
  (ContinuousLinearMap.inl ℝ (State n) (Ambient n)).comp
    ((ContinuousLinearMap.inr ℝ (Ambient n) (ℝ × Endomorphism n)).comp
      (ContinuousLinearMap.inr ℝ ℝ (Endomorphism n)))

theorem nonpositive (he : Elliptic D) {A : Endomorphism n}
    (hs : A.toLinearMap.IsSymmetric) (hn : ∀ v, ⟪u.val,A v⟫ = 0)
    (hm : ∀ v : Directions n, ⟪u.val,v.val⟫ = 0 → ⟪v.val,A v.val⟫ ≤ 0) :
    D u.val (inject n A) ≤ 0 := by
  have hdim : Module.finrank ℝ (Ambient n) = n+1 := by simp [Ambient]
  let b := hs.eigenvectorBasis hdim
  let r := hs.eigenvalues hdim
  have hb (i : Fin (n+1)) : A (b i) = r i • b i := hs.apply_eigenvectorBasis hdim i
  have ha : A = ∑ i, r i • (innerSL ℝ (b i)).smulRight (b i) := by
    ext1 v
    conv_lhs => rw [← b.sum_repr' v]
    simp only [map_sum,map_smul,hb,sum_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  rw [ha,map_sum,map_sum]
  apply Finset.sum_nonpos
  intro i _
  rw [map_smul,map_smul,smul_eq_mul]
  by_cases hi : r i = 0
  · rw [hi,zero_mul]
  let v : Directions n := ⟨b i,by simp [b.norm_eq_one]⟩
  have ho : ⟪u.val,v.val⟫ = 0 := by
    have hh := hn (b i)
    rw [hb,real_inner_smul_right] at hh
    exact (mul_eq_zero.mp hh).resolve_left hi
  have ht := hm v ho
  change ⟪b i,A (b i)⟫ ≤ 0 at ht
  rw [hb,real_inner_smul_right,real_inner_self_eq_norm_sq,b.norm_eq_one,one_pow,mul_one] at ht
  exact mul_nonpos_of_nonpos_of_nonneg ht (he u v ho).le

def constantJet (x : Ambient n) : Point n := ((0,1,projection x),0)

theorem constantJet_cont (n : ℕ) : Continuous (constantJet (n:=n)) :=
  (continuous_const.prodMk (continuous_const.prodMk
    (projection_cd n).continuous)).prodMk continuous_const

theorem at_max (he : Elliptic D) (hf : ContDiffAt ℝ 2 f u.val)
    (hm : ∀ y : Directions n, a * f y.val ≤ a * f u.val) :
    a * D u.val (delta f u.val) ≤ D u.val (constantJet u.val) * (a * f u.val) := by
  let R := shape u.val (jet f u.val)
  let A := a • R - (a * f u.val) • projection u.val
  have hs : A.toLinearMap.IsSymmetric := by
    intro v w
    change ⟪A v,w⟫ = ⟪v,A w⟫
    have hR (v w : Ambient n) : ⟪v,R w⟫ =
        fderiv ℝ (fderiv ℝ f) u.val (projection u.val w) (projection u.val v) +
        (f u.val - fderiv ℝ f u.val u.val) * ⟪projection u.val v,projection u.val w⟫ := by
      unfold R shape
      rw [ContinuousLinearMap.comp_apply,projected_inner,ContinuousLinearMap.comp_apply,
        add_apply,inner_add_right,ContinuousLinearMap.comp_apply,raiseL_apply,
        Newton.raise_inner,smul_apply,ContinuousLinearMap.id_apply,real_inner_smul_right]
      rfl
    simp only [A,sub_apply,smul_apply,inner_sub_left,inner_sub_right,
      real_inner_smul_left,real_inner_smul_right]
    rw [real_inner_comm w (R v),hR,hR,projected_inner u.val v w,
      hf.isSymmSndFDerivAt (by simp) (projection u.val v) (projection u.val w),
      real_inner_comm (projection u.val v) (projection u.val w)]
  have hn (v : Ambient n) : ⟪u.val,A v⟫ = 0 := by
    have hp (w) : ⟪u.val,projection u.val w⟫ = 0 :=
      Newton.project_normal (norm_eq_of_mem_sphere u) w
    simp only [A,R,shape,sub_apply,smul_apply,inner_sub_right,real_inner_smul_right,
      ContinuousLinearMap.comp_apply,hp,mul_zero,sub_zero]
  have hM (v : Directions n) (ho : ⟪u.val,v.val⟫ = 0) : ⟪v.val,A v.val⟫ ≤ 0 := by
    have hh : ⟪v.val,R v.val⟫ = Newton.form f u.val v.val v.val :=
      state_form f u.val v.val v.val ho ho
    simp only [A,sub_apply,smul_apply,inner_sub_right,real_inner_smul_right,hh,
      projection_apply,Newton.project,ho,zero_smul,sub_zero,real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere,one_pow,mul_one]
    exact sub_nonpos.mpr (LabelFlow.form_max hf v ho hm)
  have heq : inject n A = a • delta f u.val - (a * f u.val) • constantJet u.val := by
    change ((0,0,A),0) = a • ((0,f u.val,R),slope f u.val) -
      (a * f u.val) • ((0,1,projection u.val),0)
    simp only [Prod.smul_mk,Prod.mk_sub_mk,smul_zero,smul_eq_mul,mul_one,
      slope_zero hf hm,sub_self]
    rfl
  have h := nonpositive he hs hn hM
  rw [heq,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,sub_nonpos,mul_comm (a*f _)] at h
  exact h

end ParabolicCurvature.Analysis
