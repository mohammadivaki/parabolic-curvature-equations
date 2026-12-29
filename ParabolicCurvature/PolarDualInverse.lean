import ParabolicCurvature.PolarDualJet

/-! # The inverse shape of a reconstructed dual jet -/

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ChristoffelMinkowski.Short (Endomorphism projection projection_apply)
open InnerProductSpace

namespace ParabolicCurvature.Analysis.Polar

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

variable {n : ℕ} {σ w d v s h r : ℝ} {x y : Directions n} {p : Ambient n}
    {A B H : Endomorphism n} {κ : Fin n → ℝ} {e : Fin n → Ambient n}



theorem oblique_tangent {k : Ambient n} (hk : k ∈ Tangent x) :
    oblique x.val y.val k = k := by
  rw [oblique_apply,Submodule.mem_orthogonal_singleton_iff_inner_right.mp hk,mul_zero,
    zero_smul,sub_zero]

theorem oblique_projection (hxy : 0 < ⟪x.val,y.val⟫) (k : Ambient n) :
    oblique x.val y.val (projection y.val k) = oblique x.val y.val k := by
  have hh : oblique x.val y.val y.val = 0 := by
    rw [oblique_apply,inv_mul_cancel₀ hxy.ne',one_smul,sub_self]
  rw [projection_apply,Newton.project,map_sub,map_smul,hh,smul_zero,sub_zero]

theorem inverseShape_dualMap (hw : 0 < w) (hv : 0 < v) (hv' : w^2*v^2 = w^2 + σ*⟪p,p⟫)
    (hs : 0 < s) (hh : 0 < h) (hxy : 0 < ⟪x.val,y.val⟫) (hp : p ∈ Tangent x)
    (e : Fin n → Ambient n) (κ : Fin n → ℝ)
    {k l : Ambient n} (hk : k ∈ Tangent x) (hl : l ∈ Tangent x) :
    ⟪k,inverseShape σ w v s h x.val y.val p (dualMap σ w v s h x.val y.val p e κ) l⟫ =
      ⟪k,principalMap (fun i => (κ i)⁻¹) e l⟫ := by
  have h₁ := unfactor_tangent σ w v hp hk
  have h₂ := unfactor_tangent σ w v hp hl
  rw [inverseShape_inner,projection_self h₁,dualMap_inner,oblique_projection hxy,
    oblique_tangent h₁,oblique_tangent h₂,factor_unfactor hw hv hv',factor_unfactor hw hv hv',
    mul_inv_cancel_left₀ (by positivity)]

theorem inverseShape_dual_diagonal (hw : 0 < w) (hv : 0 < v) (hv' : w^2*v^2 = w^2 + σ*⟪p,p⟫)
    (hs : 0 < s) (hh : 0 < h) (hxy : 0 < ⟪x.val,y.val⟫) (hp : p ∈ Tangent x)
    (he : Newton.Frame x.val e) (κ : Fin n → ℝ) :
    compression (inverseShapeJet σ w v s h x.val y.val p (dualMap σ w v s h x.val y.val p e κ)) e =
      Matrix.diagonal (fun i => (κ i)⁻¹) := by
  have ht (i : Fin n) : e i ∈ Tangent x :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (he.normal i)
  ext i j
  simp only [compression,Matrix.of_apply,inverseShapeJet,
    inverseShape_dualMap hw hv hv' hs hh hxy hp e κ (ht _) (ht _),principalMap_diagonal _ he]
  by_cases hi : i = j <;> simp [hi,Ne.symm]

namespace JetParameters

variable {a b ℓ L : ℝ} {w d : ℝ → ℝ} {J : Set ℝ} {m : CurvedLaw}
    (u : JetParameters m w n a b ℓ L)

theorem inverseShape_dual (W : Warping w d J) (hJ : Icc a b ⊆ J) (hℓ : 0 < ℓ)
    (κ : Fin n → ℝ) :
    compression (inverseShapeJet m.σ (w u.height) u.angle (u.dualHeight d) (u.supportHeight d)
      u.direction.val (u.dualDirection d) u.gradient (dual d (u,κ)).1.2.2) u.frame =
      Matrix.diagonal (fun i => (κ i)⁻¹) :=
  inverseShape_dual_diagonal (x:=u.direction) (y:=u.dualPoint W hJ)
    (W.pos _ (hJ u.height_mem)).1 (u.angle_pos hℓ) u.angle_sq
    (u.dualHeight_pos W hJ) (u.supportHeight_pos W hJ) (u.dualDirection_pos W hJ)
    u.gradient_mem u.principal_frame κ

theorem inverseShape_dual_mem (W : Warping w d J) (hJ : Icc a b ⊆ J) (hℓ : 0 < ℓ)
    (hκ : κ ∈ gammaPlus n) :
    inverseShapeJet m.σ (w u.height) u.angle (u.dualHeight d) (u.supportHeight d)
      u.direction.val (u.dualDirection d) u.gradient (dual d (u,κ)).1.2.2 ∈ rootDomain n := by
  have hx : u.direction.val ≠ 0 :=
    norm_ne_zero_iff.mp ((unit_norm u.direction).trans_ne one_ne_zero)
  refine ⟨hx,one_pos,fun k hk => ?_⟩
  have ht : k.val ∈ Tangent u.direction :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hk
  have hn : k.val ≠ 0 := norm_ne_zero_iff.mp ((unit_norm k).trans_ne one_ne_zero)
  have he := inverseShape_dualMap (x:=u.direction) (y:=u.dualPoint W hJ)
    (W.pos _ (hJ u.height_mem)).1 (u.angle_pos hℓ) u.angle_sq
    (u.dualHeight_pos W hJ) (u.supportHeight_pos W hJ) (u.dualDirection_pos W hJ)
    u.gradient_mem u.frame κ ht ht
  have hp := principalMap_pos (κ:=fun i => (κ i)⁻¹) u.principal_frame
    (fun i => inv_pos.mpr (hκ i)) ht hn
  rw [← he] at hp
  simpa only [inverseShapeJet,dual,dualJet,dualPoint] using hp

theorem dual_gradient_tangent (W : Warping w d J) (hJ : Icc a b ⊆ J) (κ : Fin n → ℝ) :
    ⟪u.dualDirection d,(dual d (u,κ)).2⟫ = 0 := by
  have hh := u.supportHeight_pos W hJ
  simp only [dual,dualJet,inner_sub_right,real_inner_smul_right,
    real_inner_comm u.direction.val (u.dualDirection d),dualDirection_inner,
    real_inner_self_eq_norm_sq,u.dualDirection_unit W hJ]
  field_simp
  ring

theorem dual_position_eq (W : Warping w d J) (hJ : Icc a b ⊆ J) (κ : Fin n → ℝ) :
    Analysis.position (dual d (u,κ)) = (u.supportHeight d)⁻¹ • u.direction.val := by
  change (dual d (u,κ)).1.2.1 • (dual d (u,κ)).1.1 +
    (‖u.dualDirection d‖ ^ 2 • (dual d (u,κ)).2 -
      ⟪u.dualDirection d,(dual d (u,κ)).2⟫ • u.dualDirection d) = _
  rw [u.dual_gradient_tangent W hJ,u.dualDirection_unit W hJ,one_pow,one_smul,zero_smul,sub_zero,
    dual_position]

theorem dual_position_norm (W : Warping w d J) (hJ : Icc a b ⊆ J) (κ : Fin n → ℝ) :
    ‖Analysis.position (dual d (u,κ))‖ = (u.supportHeight d)⁻¹ := by
  rw [u.dual_position_eq W hJ,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (u.supportHeight_pos W hJ)),unit_norm,mul_one]

theorem dual_position_direction (W : Warping w d J) (hJ : Icc a b ⊆ J) (κ : Fin n → ℝ) :
    ParabolicCurvature.angle (Analysis.position (dual d (u,κ))) = u.direction.val := by
  rw [ParabolicCurvature.angle,u.dual_position_norm W hJ,u.dual_position_eq W hJ,inv_inv,
    smul_inv_smul₀ (u.supportHeight_pos W hJ).ne']

theorem dual_gradient_eq (W : Warping w d J) (hJ : Icc a b ⊆ J) :
    (-m.σ * w u.height ^ 2) •
      ((u.dualHeight d)⁻¹ • u.dualDirection d - u.supportHeight d • u.direction.val) =
      u.gradient := by
  have hw := (W.pos _ (hJ u.height_mem)).1
  have hσ : m.σ^2 = 1 := by cases m <;> norm_num [CurvedLaw.σ]
  rw [dualDirection,inv_smul_smul₀ (u.dualHeight_pos W hJ).ne',supportPosition,
    add_sub_cancel_left,supportGradient,smul_smul]
  have hc : -m.σ * w u.height ^ 2 * (-m.σ / w u.height ^ 2) = 1 := by
    field_simp
    exact hσ
  rw [hc,one_smul]

end JetParameters

end ParabolicCurvature.Analysis.Polar
