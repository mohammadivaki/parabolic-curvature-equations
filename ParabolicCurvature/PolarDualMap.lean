import ParabolicCurvature.PolarInverseShape

/-! # Reconstruction of the dual support Hessian -/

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


/-- Projection onto the tangent space at x along the ray through y. -/
def oblique (x y : Ambient n) : Endomorphism n :=
  ContinuousLinearMap.id ℝ _ - ⟪x,y⟫⁻¹ • (innerSL ℝ x).smulRight y

theorem oblique_apply (x y z : Ambient n) :
    oblique x y z = z - (⟪x,y⟫⁻¹ * ⟪x,z⟫) • y := by
  simp only [oblique,sub_apply,ContinuousLinearMap.id_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,smul_smul]

theorem oblique_transpose (x y k l : Ambient n) :
    ⟪k,oblique y x l⟫ = ⟪oblique x y k,l⟫ := by
  rw [oblique_apply,oblique_apply,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm x y,real_inner_comm x k]
  ring

theorem oblique_mem (hxy : 0 < ⟪x.val,y.val⟫) (z : Ambient n) :
    oblique x.val y.val z ∈ Tangent x := by
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  rw [oblique_apply,inner_sub_right,real_inner_smul_right]
  field_simp
  ring

theorem projection_oblique (x : Ambient n) (y : Directions n) (z : Ambient n) :
    projection y.val (oblique x y.val z) = projection y.val z := by
  have hh : projection y.val y.val = 0 := by
    rw [projection_apply,Newton.project,real_inner_self_eq_norm_sq,unit_norm,one_pow,one_smul,sub_self]
  rw [oblique_apply,map_sub,map_smul,hh,smul_zero,sub_zero]

theorem oblique_ne {k : Ambient n} (hk : k ∈ Tangent y) (hn : k ≠ 0) :
    oblique x.val y.val k ≠ 0 := by
  intro h
  have he := projection_oblique x.val y k
  rw [h,map_zero,projection_self hk] at he
  exact hn he.symm

def dualMap (σ w v s h : ℝ) (x y p : Ambient n) (e : Fin n → Ambient n)
    (κ : Fin n → ℝ) : Endomorphism n :=
  let P := factor σ w v p
  let D := principalMap (fun i => (κ i)⁻¹) e
  (s*h*v/w^2)⁻¹ • (oblique y x).comp (P.comp (D.comp (P.comp (oblique x y))))

def dualJet (σ w v s h : ℝ) (x y p : Ambient n) (e : Fin n → Ambient n)
    (κ : Fin n → ℝ) : Point n :=
  ((y,s,dualMap σ w v s h x y p e κ),h⁻¹ • x - s • y)

theorem dualMap_inner (σ w v s h : ℝ) (x y p : Ambient n) (e : Fin n → Ambient n)
    (κ : Fin n → ℝ) (k l : Ambient n) :
    ⟪k,dualMap σ w v s h x y p e κ l⟫ =
      (s*h*v/w^2)⁻¹ * ⟪factor σ w v p (oblique x y k),
        principalMap (fun i => (κ i)⁻¹) e (factor σ w v p (oblique x y l))⟫ := by
  simp only [dualMap,smul_apply,ContinuousLinearMap.comp_apply,real_inner_smul_right,
    oblique_transpose x y,← factor_symm]

theorem principalMap_pos (he : Newton.Frame x.val e) (hκ : κ ∈ gammaPlus n)
    {k : Ambient n} (hk : k ∈ Tangent x) (hn : k ≠ 0) : 0 < ⟪k,principalMap κ e k⟫ := by
  have hex : ∑ i, ⟪e i,k⟫ • e i = k := (he.expansion k).trans (projection_self hk)
  have hi : ∃ i, ⟪e i,k⟫ ≠ 0 := by
    by_contra! h
    simp [h] at hex
    exact hn hex.symm
  obtain ⟨i,hi⟩ := hi
  rw [principalMap_inner]
  simp only [mul_assoc,← sq]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hκ j).le (sq_nonneg _))
    ⟨i,Finset.mem_univ _,mul_pos (hκ i) (sq_pos_of_ne_zero hi)⟩

theorem dualJet_strict (hw : 0 < w) (hv : 0 < v) (hv' : w^2*v^2 = w^2 + σ*⟪p,p⟫)
    (hs : 0 < s) (hh : 0 < h) (hxy : 0 < ⟪x.val,y.val⟫) (hp : p ∈ Tangent x)
    (he : Newton.Frame x.val e) (hκ : κ ∈ gammaPlus n) :
    StrictJet (dualJet σ w v s h x.val y.val p e κ) := by
  refine ⟨hs,fun k hk => ?_⟩
  have ht : k.val ∈ Tangent y :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hk
  have hn : k.val ≠ 0 := norm_ne_zero_iff.mp ((unit_norm k).trans_ne one_ne_zero)
  have hL : oblique x.val y.val k.val ≠ 0 := oblique_ne ht hn
  have hP : factor σ w v p (oblique x.val y.val k.val) ≠ 0 :=
    (map_ne_zero_iff _ (factor_injective hw hv hv')).mpr hL
  change 0 < ⟪k.val,dualMap σ w v s h x.val y.val p e κ k.val⟫
  rw [dualMap_inner]
  exact mul_pos (by positivity) (principalMap_pos he (fun i => inv_pos.mpr (hκ i))
    (factor_tangent _ _ _ hp (oblique_mem hxy _)) hP)

theorem dualJet_mem (hw : 0 < w) (hv : 0 < v) (hv' : w^2*v^2 = w^2 + σ*⟪p,p⟫)
    (hs : 0 < s) (hh : 0 < h) (hxy : 0 < ⟪x.val,y.val⟫) (hp : p ∈ Tangent x)
    (he : Newton.Frame x.val e) (hκ : κ ∈ gammaPlus n) :
    dualJet σ w v s h x.val y.val p e κ ∈ rootDomain n :=
  ⟨norm_ne_zero_iff.mp ((unit_norm y).trans_ne one_ne_zero),
    dualJet_strict hw hv hv' hs hh hxy hp he hκ⟩

theorem projected_state (g : Ambient n → ℝ) (y : Directions n) (k l : Ambient n) :
    ⟪k,(Short.state g y.val).2.2 l⟫ =
      ⟪projection y.val k,(Short.state g y.val).2.2 (projection y.val l)⟫ := by
  simp only [Short.state,Short.shape,ContinuousLinearMap.comp_apply,projection_inner,
    projection_self (projection_mem _ _)]

theorem dualMap_of_inverse (hw : 0 < w) (hv : 0 < v) (hv' : w^2*v^2 = w^2 + σ*⟪p,p⟫)
    (hs : 0 < s) (hh : 0 < h) (hxy : 0 < ⟪x.val,y.val⟫) (hp : p ∈ Tangent x)
    (he : Newton.Frame x.val e)
    (hA : ∀ k l, ⟪k,A l⟫ = ⟪projection y.val k,A (projection y.val l)⟫)
    (hd : ∀ i, inverseShape σ w v s h x.val y.val p A (e i) = (κ i)⁻¹ • e i) :
    dualMap σ w v s h x.val y.val p e κ = A := by
  ext l : 1
  apply ext_inner_left ℝ
  intro k
  rw [dualMap_inner,← inverseShape_principal he hd (factor_tangent _ _ _ hp (oblique_mem hxy l)),
    inverseShape_inner,unfactor_factor hw hv hv',unfactor_factor hw hv hv',
    projection_self (oblique_mem hxy k),inv_mul_cancel_left₀ (by positivity)]
  rw [hA (oblique x.val y.val k),projection_oblique,
    projection_self (projection_mem _ _),projection_oblique,hA k l]

theorem dualJet_data {g : Ambient n → ℝ}
    (hw : 0 < w) (hv : 0 < v) (hv' : w^2*v^2 = w^2 + σ*⟪p,p⟫)
    (hs : 0 < s) (hh : 0 < h) (hxy : 0 < ⟪x.val,y.val⟫) (hp : p ∈ Tangent x)
    (he : Newton.Frame x.val e)
    (hd : ∀ i, inverseShape σ w v s h x.val y.val p (Short.state g y.val).2.2 (e i) =
      (κ i)⁻¹ • e i)
    (hg : g y.val = s) (hy : s • y.val + (data g y.val).2 = h⁻¹ • x.val) :
    dualJet σ w v s h x.val y.val p e κ = data g y.val := by
  have hA := dualMap_of_inverse hw hv hv' hs hh hxy hp he (projected_state g y) hd
  rw [dualJet,hA,← hy,add_sub_cancel_left,← hg]
  rfl

section Continuity

variable {Y : Type*} [TopologicalSpace Y] {z : Y} {W V S H : Y → ℝ}
    {X U P : Y → Ambient n} {E : Y → Fin n → Ambient n} {K : Y → Fin n → ℝ}

theorem mixedRank_cont (hx : ContinuousAt X z) (hu : ContinuousAt U z) :
    ContinuousAt (fun y => (innerSL ℝ (X y)).smulRight (U y)) z := by
  let L := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (Ambient n) (Ambient n)
  have hh := (toDual ℝ (Ambient n)).continuous.continuousAt.comp hx
  exact (L.continuous.continuousAt.comp hh).clm_apply hu

theorem oblique_cont (hx : ContinuousAt X z) (hu : ContinuousAt U z)
    (hxu : 0 < ⟪X z,U z⟫) :
    ContinuousAt (fun y => oblique (X y) (U y)) z := by
  have hc : ContinuousAt (fun y => ⟪X y,U y⟫) z := hx.inner hu
  exact continuousAt_const.sub ((hc.inv₀ hxu.ne').smul (mixedRank_cont hx hu))

theorem factor_cont (σ : ℝ) (hw : ContinuousAt W z) (hv : ContinuousAt V z)
    (hp : ContinuousAt P z) (hw' : 0 < W z) (hv' : 0 < V z) :
    ContinuousAt (fun y => factor σ (W y) (V y) (P y)) z := by
  have hc : ContinuousAt (fun y => σ / (W y ^ 2 * V y * (1+V y))) z :=
    continuousAt_const.div (((hw.pow 2).mul hv).mul (continuousAt_const.add hv))
      (show W z ^ 2 * V z * (1+V z) ≠ 0 by positivity)
  have hI : ContinuousAt (fun _ : Y => ContinuousLinearMap.id ℝ (Ambient n)) z := continuousAt_const
  exact (hw.inv₀ hw'.ne').smul (hI.sub (hc.smul (mixedRank_cont hp hp)))

theorem dualJet_cont (σ : ℝ) (hw : ContinuousAt W z) (hv : ContinuousAt V z)
    (hs : ContinuousAt S z) (hh : ContinuousAt H z)
    (hx : ContinuousAt X z) (hu : ContinuousAt U z) (hp : ContinuousAt P z)
    (he : ContinuousAt E z) (hk : ContinuousAt K z)
    (hw' : 0 < W z) (hv' : 0 < V z) (hs' : 0 < S z) (hh' : 0 < H z)
    (hxu : 0 < ⟪X z,U z⟫) (hk' : K z ∈ gammaPlus n) :
    ContinuousAt (fun y => dualJet σ (W y) (V y) (S y) (H y)
      (X y) (U y) (P y) (E y) (K y)) z := by
  have hP := factor_cont σ hw hv hp hw' hv'
  have hK : ContinuousAt (fun y => fun i => (K y i)⁻¹) z := by
    refine continuousAt_pi.mpr fun i => ?_
    have hi : ContinuousAt (fun y => K y i) z := (continuous_apply i).continuousAt.comp hk
    exact hi.inv₀ (hk' i).ne'
  have hD := principalMap_cont he hK
  have hL := oblique_cont hx hu hxu
  have hT := oblique_cont hu hx ((real_inner_comm (X z) (U z)).symm ▸ hxu)
  have hc : ContinuousAt (fun y => S y * H y * V y / W y ^ 2) z :=
    (((hs.mul hh).mul hv).div (hw.pow 2) (pow_ne_zero _ hw'.ne'))
  have hi := hc.inv₀ (show S z * H z * V z / W z ^ 2 ≠ 0 by positivity)
  have hA := hi.smul (hT.clm_comp (hP.clm_comp (hD.clm_comp (hP.clm_comp hL))))
  exact (hu.prodMk (hs.prodMk hA)).prodMk
    (((hh.inv₀ hh'.ne').smul hx).sub (hs.smul hu))

end Continuity

end ParabolicCurvature.Analysis.Polar
