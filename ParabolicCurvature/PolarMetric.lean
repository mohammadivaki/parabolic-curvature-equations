import ParabolicCurvature.CurvedGraph

/-! # The symmetric square root and inverse square root of the radial metric -/

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ChristoffelMinkowski.Short (Endomorphism)
open InnerProductSpace

namespace ParabolicCurvature.Analysis.Polar

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000

variable {n : ℕ} {σ w v : ℝ} {p : Ambient n}

/-- The inverse square root of w² I + σ p ⊗ p. -/
def factor (σ w v : ℝ) (p : Ambient n) : Endomorphism n :=
  w⁻¹ • (ContinuousLinearMap.id ℝ _ -
    (σ / (w^2*v*(1+v))) • (innerSL ℝ p).smulRight p)

/-- The positive square root of the same metric. -/
def unfactor (σ w v : ℝ) (p : Ambient n) : Endomorphism n :=
  w • (ContinuousLinearMap.id ℝ _ +
    (σ / (w^2*(1+v))) • (innerSL ℝ p).smulRight p)

theorem factor_apply (σ w v : ℝ) (p k : Ambient n) :
    factor σ w v p k = w⁻¹ • (k - (σ/(w^2*v*(1+v)) * ⟪p,k⟫) • p) := by
  simp only [factor,smul_apply,sub_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,
    smul_smul]

theorem unfactor_apply (σ w v : ℝ) (p k : Ambient n) :
    unfactor σ w v p k = w • (k + (σ/(w^2*(1+v)) * ⟪p,k⟫) • p) := by
  simp only [unfactor,smul_apply,add_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,
    smul_smul]

@[simp] theorem factor_zero (σ w v : ℝ) :
    factor (n:=n) σ w v 0 = w⁻¹ • ContinuousLinearMap.id ℝ _ := by
  ext k : 1
  simp [factor_apply]

@[simp] theorem unfactor_zero (σ w v : ℝ) :
    unfactor (n:=n) σ w v 0 = w • ContinuousLinearMap.id ℝ _ := by
  ext k : 1
  simp [unfactor_apply]

theorem factor_symm (σ w v : ℝ) (p k l : Ambient n) :
    ⟪factor σ w v p k,l⟫ = ⟪k,factor σ w v p l⟫ := by
  rw [factor_apply,factor_apply,real_inner_smul_left,real_inner_smul_right,
    inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,real_inner_comm k p]
  ring

theorem unfactor_symm (σ w v : ℝ) (p k l : Ambient n) :
    ⟪unfactor σ w v p k,l⟫ = ⟪k,unfactor σ w v p l⟫ := by
  rw [unfactor_apply,unfactor_apply,real_inner_smul_left,real_inner_smul_right,
    inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,real_inner_comm k p]
  ring

theorem factor_selfAdjoint (σ w v : ℝ) (p : Ambient n) : IsSelfAdjoint (factor σ w v p) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (factor_symm σ w v p)

theorem unfactor_selfAdjoint (σ w v : ℝ) (p : Ambient n) : IsSelfAdjoint (unfactor σ w v p) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (unfactor_symm σ w v p)

theorem factor_tangent (σ w v : ℝ) {x : Directions n} (hp : p ∈ Tangent x)
    {k : Ambient n} (hk : k ∈ Tangent x) : factor σ w v p k ∈ Tangent x := by
  rw [factor_apply]
  exact (Tangent x).smul_mem _ ((Tangent x).sub_mem hk ((Tangent x).smul_mem _ hp))

theorem unfactor_tangent (σ w v : ℝ) {x : Directions n} (hp : p ∈ Tangent x)
    {k : Ambient n} (hk : k ∈ Tangent x) : unfactor σ w v p k ∈ Tangent x := by
  rw [unfactor_apply]
  exact (Tangent x).smul_mem _ ((Tangent x).add_mem hk ((Tangent x).smul_mem _ hp))

section Smooth

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {z : X}
    {W V : X → ℝ} {P : X → Ambient n}

theorem smooth_rank (hp : ContDiffAt ℝ ∞ P z) :
    ContDiffAt ℝ ∞ (fun y => (innerSL ℝ (P y)).smulRight (P y)) z := by
  let L := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (Ambient n) (Ambient n)
  have hh := (toDual ℝ (Ambient n)).toContinuousLinearEquiv.contDiff.contDiffAt.comp z hp
  exact (L.contDiff.contDiffAt.comp z hh).clm_apply hp

theorem factor_smooth (σ : ℝ) (hw : ContDiffAt ℝ ∞ W z) (hv : ContDiffAt ℝ ∞ V z)
    (hp : ContDiffAt ℝ ∞ P z) (hw' : 0 < W z) (hv' : 0 < V z) :
    ContDiffAt ℝ ∞ (fun y => factor σ (W y) (V y) (P y)) z := by
  have hc : ContDiffAt ℝ ∞ (fun y => σ / (W y^2*V y*(1+V y))) z :=
    contDiffAt_const.div (((hw.pow 2).mul hv).mul (contDiffAt_const.add hv)) (by positivity)
  exact (hw.inv hw'.ne').smul (contDiffAt_const.sub (hc.smul (smooth_rank hp)))

theorem unfactor_smooth (σ : ℝ) (hw : ContDiffAt ℝ ∞ W z) (hv : ContDiffAt ℝ ∞ V z)
    (hp : ContDiffAt ℝ ∞ P z) (hw' : 0 < W z) (hv' : 0 < V z) :
    ContDiffAt ℝ ∞ (fun y => unfactor σ (W y) (V y) (P y)) z := by
  have hc : ContDiffAt ℝ ∞ (fun y => σ / (W y^2*(1+V y))) z :=
    contDiffAt_const.div ((hw.pow 2).mul (contDiffAt_const.add hv)) (by positivity)
  exact hw.smul (contDiffAt_const.add (hc.smul (smooth_rank hp)))

end Smooth

section Identities

variable (hw : 0 < w) (hv : 0 < v) (he : w^2*v^2 = w^2 + σ * ⟪p,p⟫)
include hw hv he

theorem inner_factor (k : Ambient n) :
    ⟪p,factor σ w v p k⟫ = ⟪p,k⟫/(w*v) := by
  rw [factor_apply,real_inner_smul_right,inner_sub_right,real_inner_smul_right]
  field_simp
  linear_combination ⟪p,k⟫ * he

theorem inner_unfactor (k : Ambient n) :
    ⟪p,unfactor σ w v p k⟫ = w*v*⟪p,k⟫ := by
  rw [unfactor_apply,real_inner_smul_right,inner_add_right,real_inner_smul_right]
  field_simp
  linear_combination -⟪p,k⟫ * he

theorem unfactor_factor (k : Ambient n) :
    unfactor σ w v p (factor σ w v p k) = k := by
  apply ext_inner_right ℝ
  intro l
  rw [unfactor_apply,inner_factor hw hv he,factor_apply,real_inner_smul_left,inner_add_left,
    real_inner_smul_left,inner_sub_left,real_inner_smul_left,real_inner_smul_left]
  field_simp
  ring

theorem factor_unfactor (k : Ambient n) :
    factor σ w v p (unfactor σ w v p k) = k := by
  apply ext_inner_right ℝ
  intro l
  rw [factor_symm,unfactor_symm,unfactor_factor hw hv he]

theorem unfactor_metric (k l : Ambient n) :
    ⟪unfactor σ w v p k,unfactor σ w v p l⟫ =
      σ * ⟪p,k⟫ * ⟪p,l⟫ + w^2 * ⟪k,l⟫ := by
  rw [unfactor_apply σ w v p k,real_inner_smul_left,inner_add_left,real_inner_smul_left,
    inner_unfactor hw hv he,unfactor_apply,real_inner_smul_right,inner_add_right,
    real_inner_smul_right,real_inner_comm k p]
  field_simp
  ring

theorem factor_metric (k l : Ambient n) :
    σ * ⟪p,factor σ w v p k⟫ * ⟪p,factor σ w v p l⟫ +
      w^2 * ⟪factor σ w v p k,factor σ w v p l⟫ = ⟪k,l⟫ := by
  rw [← unfactor_metric hw hv he,unfactor_factor hw hv he,unfactor_factor hw hv he]



theorem factor_comp_unfactor :
    (factor σ w v p).comp (unfactor σ w v p) = ContinuousLinearMap.id ℝ _ :=
  by ext k : 1; exact factor_unfactor hw hv he k

theorem unfactor_comp_factor :
    (unfactor σ w v p).comp (factor σ w v p) = ContinuousLinearMap.id ℝ _ :=
  by ext k : 1; exact unfactor_factor hw hv he k

theorem factor_injective : Function.Injective (factor σ w v p) :=
  Function.LeftInverse.injective (unfactor_factor hw hv he)

theorem unfactor_injective : Function.Injective (unfactor σ w v p) :=
  Function.LeftInverse.injective (factor_unfactor hw hv he)

theorem unfactor_positive {k : Ambient n} (hk : k ≠ 0) : 0 < ⟪k,unfactor σ w v p k⟫ := by
  have hh : 0 < ⟪k,k⟫ := by rw [real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.mpr hk) _
  rw [unfactor_apply,real_inner_smul_right,inner_add_right,real_inner_smul_right,
    real_inner_comm p k,mul_assoc _ ⟪p,k⟫,← sq]
  apply mul_pos hw
  rcases le_total 0 σ with hs|hs
  · exact add_pos_of_pos_of_nonneg hh (by positivity)
  have hc := mul_le_mul_of_nonpos_left (real_inner_mul_inner_self_le p k) hs
  have hi := mul_pos (mul_pos (pow_pos hw 2) (add_pos hv (pow_pos hv 2))) hh
  field_simp
  nlinarith only [hc,hi,congrArg (· * ⟪k,k⟫) he]

theorem factor_positive {k : Ambient n} (hk : k ≠ 0) : 0 < ⟪k,factor σ w v p k⟫ := by
  have hn : factor σ w v p k ≠ 0 := by
    intro hz
    exact hk (factor_injective hw hv he (hz.trans (map_zero _).symm))
  rw [real_inner_comm]
  simpa only [unfactor_factor hw hv he] using unfactor_positive hw hv he hn

end Identities

theorem factor_normal (σ w v : ℝ) {x : Directions n} (hp : p ∈ Tangent x) :
    factor σ w v p x.val = w⁻¹ • x.val := by
  rw [factor_apply,real_inner_comm,Submodule.mem_orthogonal_singleton_iff_inner_right.mp hp,
    mul_zero,zero_smul,sub_zero]

theorem unfactor_normal (σ w v : ℝ) {x : Directions n} (hp : p ∈ Tangent x) :
    unfactor σ w v p x.val = w • x.val := by
  rw [unfactor_apply,real_inner_comm,Submodule.mem_orthogonal_singleton_iff_inner_right.mp hp,
    mul_zero,zero_smul,add_zero]

namespace Geometry.At

variable {m : CurvedLaw} {a b : ℝ} {Z : Geometry n m a b}
    {s : Ambient n → ℝ} {x : Directions n} {k l : Ambient n}

/-- Tangent directions transformed by the inverse square root give a frame
for the radial graph with the original inner products. -/
theorem metric_frame (h : Z.At s x) (hk : k ∈ Tangent x) (hl : l ∈ Tangent x) :
    let P := factor m.σ (Z.θ (s x.val)) (Z.tilt s x.val) (grad s x.val)
    Z.metric (fderiv ℝ (Z.graph s) x.val (P k))
      (fderiv ℝ (Z.graph s) x.val (P l)) = ⟪k,l⟫ := by
  intro P
  have h₁ : P k ∈ Tangent x := factor_tangent _ _ _ (grad_tangent _ _) hk
  have h₂ : P l ∈ Tangent x := factor_tangent _ _ _ (grad_tangent _ _) hl
  rw [h.derivative,h.derivative,Z.pull _ h.height x _ _ _ h₁ _ h₂,
    ← grad_apply _ _ h₁,← grad_apply _ _ h₂]
  exact factor_metric (Z.positive _ h.height) h.pos h.tilt_sq k l

theorem metric_unfactor (h : Z.At s x) (hk : k ∈ Tangent x) (hl : l ∈ Tangent x) :
    let Q := unfactor m.σ (Z.θ (s x.val)) (Z.tilt s x.val) (grad s x.val)
    Z.metric (fderiv ℝ (Z.graph s) x.val k)
      (fderiv ℝ (Z.graph s) x.val l) = ⟪Q k,Q l⟫ := by
  intro Q
  rw [h.derivative,h.derivative,Z.pull _ h.height x _ _ _ hk _ hl,
    ← grad_apply _ _ hk,← grad_apply _ _ hl]
  exact (unfactor_metric (Z.positive _ h.height) h.pos h.tilt_sq k l).symm

end Geometry.At

end ParabolicCurvature.Analysis.Polar
