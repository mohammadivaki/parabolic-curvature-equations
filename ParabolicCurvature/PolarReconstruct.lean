import ParabolicCurvature.PolarShape

/-! # Reconstruction of the radial Hessian from the principal curvatures -/

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ChristoffelMinkowski.Short (Endomorphism projection projection_apply)
open InnerProductSpace

namespace ParabolicCurvature.Analysis.Polar

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000

variable {n : ℕ} {σ w d v r : ℝ} {p : Ambient n} {x : Directions n}
    {κ : Fin n → ℝ} {e : Fin n → Ambient n} {s : Ambient n → ℝ}

/-- The shape operator in the orthonormal angular frame. -/
def principalMap (κ : Fin n → ℝ) (e : Fin n → Ambient n) : Endomorphism n :=
  ∑ i, κ i • (innerSL ℝ (e i)).smulRight (e i)

theorem principalMap_apply (κ : Fin n → ℝ) (e : Fin n → Ambient n) (k : Ambient n) :
    principalMap κ e k = ∑ i, (κ i * ⟪e i,k⟫) • e i := by
  simp only [principalMap,sum_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply,smul_smul]

theorem principalMap_inner (κ : Fin n → ℝ) (e : Fin n → Ambient n) (h k : Ambient n) :
    ⟪h,principalMap κ e k⟫ = ∑ i, κ i * ⟪e i,h⟫ * ⟪e i,k⟫ := by
  rw [principalMap_apply,inner_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [real_inner_smul_right,real_inner_comm (e i) h]
    ring

theorem principalMap_diagonal (κ : Fin n → ℝ) (he : Newton.Frame x.val e) (i j : Fin n) :
    ⟪e i,principalMap κ e (e j)⟫ = Matrix.diagonal κ i j := by
  simp [principalMap_inner,he.orth,Matrix.diagonal_apply,mul_ite]
  split_ifs with h h' <;> grind

/-- Recover the jet variable ∇²r + r I, projecting both entries onto the
round tangent space. Here Q is the positive square root of the radial metric. -/
def reconstructMap (σ w d v r : ℝ) (x p : Ambient n) (e : Fin n → Ambient n)
    (κ : Fin n → ℝ) : Endomorphism n :=
  let Q := unfactor σ w v p
  let L := Q.comp ((principalMap κ e).comp Q)
  (projection x).comp ((r • ContinuousLinearMap.id ℝ _ +
    σ • ((w*d) • ContinuousLinearMap.id ℝ _ + (2*σ*d/w) • (innerSL ℝ p).smulRight p -
    v • L)).comp (projection x))

def reconstruct (σ w d v r : ℝ) (x p : Ambient n) (e : Fin n → Ambient n)
    (κ : Fin n → ℝ) : Point n :=
  ((x,r,reconstructMap σ w d v r x p e κ),p)

theorem projection_self {h : Ambient n} (hh : h ∈ Tangent x) :
    projection x.val h = h := by
  rw [projection_apply,Newton.project,Submodule.mem_orthogonal_singleton_iff_inner_right.mp hh,
    zero_smul,sub_zero]

theorem projection_inner (x h k : Ambient n) : ⟪h,projection x k⟫ = ⟪projection x h,k⟫ := by
  rw [projection_apply,projection_apply,Newton.project,Newton.project,inner_sub_left,
    inner_sub_right,real_inner_smul_left,real_inner_smul_right,real_inner_comm x h]
  ring

theorem projection_mem (x : Directions n) (k : Ambient n) : projection x.val k ∈ Tangent x :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (Newton.project_normal (unit_norm x) k)

theorem reconstructMap_inner (σ w d v r : ℝ) (p : Ambient n) (e : Fin n → Ambient n)
    (κ : Fin n → ℝ) {h k : Ambient n} (hh : h ∈ Tangent x) (hk : k ∈ Tangent x) :
    ⟪h,reconstructMap σ w d v r x.val p e κ k⟫ =
      r * ⟪h,k⟫ + σ * (w*d * ⟪h,k⟫ + 2*σ*d/w * ⟪p,h⟫ * ⟪p,k⟫ -
        v * ⟪unfactor σ w v p h,principalMap κ e (unfactor σ w v p k)⟫) := by
  simp only [reconstructMap,ContinuousLinearMap.comp_apply,projection_self hk,projection_inner,
    projection_self hh,add_apply,smul_apply,sub_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply,innerSL_apply_apply]
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,inner_sub_right,
    inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_comm p h,← unfactor_symm]
  ring

section Continuous

variable {Y : Type*} [TopologicalSpace Y] {z : Y} {W D V R : Y → ℝ}
    {X P : Y → Ambient n} {E : Y → Fin n → Ambient n} {K : Y → Fin n → ℝ}

private theorem cont_rank (hp : ContinuousAt P z) :
    ContinuousAt (fun y => (innerSL ℝ (P y)).smulRight (P y)) z := by
  let L := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (Ambient n) (Ambient n)
  have hh := (toDual ℝ (Ambient n)).continuous.continuousAt.comp hp
  exact (L.continuous.continuousAt.comp hh).clm_apply hp

theorem principalMap_cont (he : ContinuousAt E z) (hk : ContinuousAt K z) :
    ContinuousAt (fun y => principalMap (K y) (E y)) z := by
  unfold principalMap
  unfold ContinuousAt
  refine tendsto_finsetSum _ fun i _ => ?_
  have hi : ContinuousAt (fun y => E y i) z := (continuous_apply i).continuousAt.comp he
  have hj : ContinuousAt (fun y => K y i) z := (continuous_apply i).continuousAt.comp hk
  exact (hj.smul (cont_rank hi)).tendsto

theorem reconstruct_cont (σ : ℝ)
    (hw : ContinuousAt W z) (hd : ContinuousAt D z) (hv : ContinuousAt V z)
    (hr : ContinuousAt R z) (hx : ContinuousAt X z) (hp : ContinuousAt P z)
    (he : ContinuousAt E z) (hk : ContinuousAt K z) (hw' : 0 < W z) (hv' : 0 < V z) :
    ContinuousAt (fun y => reconstruct σ (W y) (D y) (V y) (R y) (X y) (P y) (E y) (K y)) z := by
  have hh := cont_rank hp
  have hQ : ContinuousAt (fun y => unfactor σ (W y) (V y) (P y)) z := by
    have h₁ : ContinuousAt (fun y => W y^2*(1+V y)) z :=
      (hw.pow 2).mul (continuousAt_const.add hv)
    have hc : ContinuousAt (fun y => σ / (W y^2*(1+V y))) z :=
      continuousAt_const.div h₁ (show W z ^ 2 * (1 + V z) ≠ 0 by positivity)
    have hI : ContinuousAt (fun _ : Y => ContinuousLinearMap.id ℝ (Ambient n)) z := continuousAt_const
    exact hw.smul (hI.add (hc.smul hh))
  have hL := hQ.clm_comp ((principalMap_cont he hk).clm_comp hQ)
  have hu := (projection_cd n).continuous.continuousAt.comp hx
  have hI : ContinuousAt (fun _ : Y => ContinuousLinearMap.id ℝ (Ambient n)) z := continuousAt_const
  have h₀ : ContinuousAt (fun y => 2 * σ * D y / W y) z :=
    (continuousAt_const.mul hd).div hw hw'.ne'
  have hσ : ContinuousAt (fun _ : Y => σ) z := continuousAt_const
  have hA := (hr.smul hI).add
    (hσ.smul ((((hw.mul hd).smul hI).add (h₀.smul hh)).sub (hv.smul hL)))
  have hB : ContinuousAt (fun y => reconstructMap σ (W y) (D y) (V y) (R y) (X y) (P y)
      (E y) (K y)) z := hu.clm_comp (hA.clm_comp hu)
  exact (hx.prodMk (hr.prodMk hB)).prodMk hp

end Continuous

section Shape

variable (hσ : σ^2 = 1) (hw : 0 < w) (hv : 0 < v) (hv' : w^2*v^2 = w^2 + σ*⟪p,p⟫)
    (hp : p ∈ Tangent x)
include hσ hw hv hv' hp

theorem reconstruct_shape (d r : ℝ) (e : Fin n → Ambient n) (κ : Fin n → ℝ)
    {h k : Ambient n} (hh : h ∈ Tangent x) (hk : k ∈ Tangent x) :
    ⟪h,shapeMap σ w d v r p (reconstructMap σ w d v r x.val p e κ) k⟫ =
      ⟪h,principalMap κ e k⟫ := by
  rw [shapeMap_inner,secondMap_inner,reconstructMap_inner _ _ _ _ _ _ _ _
    (factor_tangent _ _ _ hp hh) (factor_tangent _ _ _ hp hk),
    unfactor_factor hw hv hv',unfactor_factor hw hv hv']
  rw [add_sub_cancel_left,← mul_assoc σ σ,← sq,hσ,one_mul,sub_sub_cancel,mul_div_cancel_left₀ _ hv.ne']

theorem reconstruct_diagonal (d r : ℝ) (κ : Fin n → ℝ) (he : Newton.Frame x.val e) :
    compression (shapeJet σ w d v (reconstruct σ w d v r x.val p e κ)) e =
      Matrix.diagonal κ := by
  have ht (i : Fin n) : e i ∈ Tangent x :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (he.normal i)
  ext i j
  simp only [compression,Matrix.of_apply,shapeJet,reconstruct,
    reconstruct_shape hσ hw hv hv' hp d r e κ (ht _) (ht _),principalMap_diagonal κ he]
  by_cases hi : i = j <;> simp [hi,Ne.symm]

theorem reconstruct_rootDomain (d r : ℝ) (he : Newton.Frame x.val e)
    (hκ : κ ∈ gammaPlus n) :
    shapeJet σ w d v (reconstruct σ w d v r x.val p e κ) ∈ rootDomain n := by
  let z := shapeJet σ w d v (reconstruct σ w d v r x.val p e κ)
  have hn : z.1.1 = x.val := rfl
  have he' : Newton.Frame (unitNormal z) e := by
    rw [unitNormal,hn,unit_norm,inv_one,one_smul]
    exact he
  have hx : x.val ≠ 0 := norm_ne_zero_iff.mp ((unit_norm x).trans_ne one_ne_zero)
  refine ⟨hx,one_pos,?_⟩
  intro u hu
  obtain ⟨j,hj⟩ := tangent_component he' (v:=u) hu
  have hh := compression_quadratic z e (fun i ↦ ⟪e i,u.val⟫)
  have hd : compression z e = Matrix.diagonal κ :=
    reconstruct_diagonal hσ hw hv hv' hp d r κ he
  rw [tangent_expand he' hu,hd] at hh
  simp only [Matrix.diagonal_apply,mul_ite,mul_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,← sq] at hh
  change 0 < ⟪u.val,z.1.2.2 u.val⟫
  rw [hh]
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (sq_nonneg _) (hκ i).le)
    ⟨j,Finset.mem_univ j,mul_pos (sq_pos_of_ne_zero hj) (hκ j)⟩

end Shape


theorem slope_mem (s : Ambient n → ℝ) (x : Directions n) : slope s x.val ∈ Tangent x :=
  projection_mem x _

theorem data_shape_symm (hs : Newton.Smooth s) (σ w d v : ℝ)
    {h k : Ambient n} (hh : h ∈ Tangent x) (hk : k ∈ Tangent x) :
    ⟪h,(shapeJet σ w d v (data s x.val)).1.2.2 k⟫ =
      ⟪k,(shapeJet σ w d v (data s x.val)).1.2.2 h⟫ := by
  have ht (a : Ambient n) (ha : a ∈ Tangent x) :
      ⟪x.val,factor σ w v (slope s x.val) a⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (factor_tangent _ _ _ (slope_mem s x) ha)
  simp only [shapeJet,data,shapeMap_inner,secondMap_inner,
    Short.state_form _ _ _ _ (ht h hh) (ht k hk),
    Short.state_form _ _ _ _ (ht k hk) (ht h hh),Newton.form]
  rw [(hs x).isSymmSndFDerivAt (by simp) (factor σ w v (slope s x.val) k)
    (factor σ w v (slope s x.val) h),
    real_inner_comm (factor σ w v (slope s x.val) k) (factor σ w v (slope s x.val) h)]
  ring

theorem data_shape_inner (hs : Newton.Smooth s) (he : Newton.Frame x.val e)
    (hκ : compression (shapeJet σ w d v (data s x.val)) e = Matrix.diagonal κ)
    {h k : Ambient n} (hh : h ∈ Tangent x) (hk : k ∈ Tangent x) :
    ⟪h,(shapeJet σ w d v (data s x.val)).1.2.2 k⟫ = ⟪h,principalMap κ e k⟫ := by
  have ht (i : Fin n) : e i ∈ Tangent x :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (he.normal i)
  have hc (i j : Fin n) : ⟪e i,(shapeJet σ w d v (data s x.val)).1.2.2 (e j)⟫ =
      ⟪e i,principalMap κ e (e j)⟫ := by
    rw [principalMap_diagonal κ he,← hκ,compression,Matrix.of_apply,
      data_shape_symm hs σ w d v (ht i) (ht j)]
    ring
  have hex (a : Ambient n) (ha : a ∈ Tangent x) : ∑ i, ⟪e i,a⟫ • e i = a :=
    (he.expansion a).trans (projection_self ha)
  rw [← hex h hh,← hex k hk]
  simp only [map_sum,map_smul,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,hc]

theorem reconstructMap_eq {A : Endomorphism n} (hσ : σ^2 = 1) (hw : 0 < w) (hv : 0 < v)
    (hv' : w^2*v^2 = w^2 + σ*⟪p,p⟫) (hp : p ∈ Tangent x)
    (hA : ∀ {h k : Ambient n}, h ∈ Tangent x → k ∈ Tangent x →
      ⟪h,shapeMap σ w d v r p A k⟫ = ⟪h,principalMap κ e k⟫)
    {h k : Ambient n} (hh : h ∈ Tangent x) (hk : k ∈ Tangent x) :
    ⟪h,reconstructMap σ w d v r x.val p e κ k⟫ = ⟪h,A k⟫ := by
  have hn : σ ≠ 0 := by
    intro h
    simp [h] at hσ
  have hh' := unfactor_tangent σ w v hp hh
  have hk' := unfactor_tangent σ w v hp hk
  have ht := (reconstruct_shape hσ hw hv hv' hp d r e κ hh' hk').trans (hA hh' hk').symm
  rw [shapeMap_inner,shapeMap_inner,factor_unfactor hw hv hv',factor_unfactor hw hv hv',
    secondMap_inner,secondMap_inner,div_left_inj₀ hv.ne',sub_right_inj,mul_right_inj' hn,
    sub_left_inj] at ht
  exact ht

theorem reconstruct_data (hs : Newton.Smooth s)
    (hσ : σ^2 = 1) (hw : 0 < w) (hv : 0 < v)
    (hv' : w^2*v^2 = w^2 + σ*⟪(data s x.val).2,(data s x.val).2⟫)
    (he : Newton.Frame x.val e)
    (hκ : compression (shapeJet σ w d v (data s x.val)) e = Matrix.diagonal κ) :
    reconstruct σ w d v (s x.val) x.val (data s x.val).2 e κ = data s x.val := by
  let p := (data s x.val).2
  have hp : p ∈ Tangent x := slope_mem s x
  have hu {h k : Ambient n} (hh : h ∈ Tangent x) (hk : k ∈ Tangent x) :
      ⟪h,reconstructMap σ w d v (s x.val) x.val p e κ k⟫ = ⟪h,(Short.state s x.val).2.2 k⟫ :=
    reconstructMap_eq hσ hw hv hv' hp (fun hh hk => data_shape_inner hs he hκ hh hk) hh hk
  have heq : reconstructMap σ w d v (s x.val) x.val p e κ = (Short.state s x.val).2.2 := by
    ext k : 1
    apply ext_inner_left ℝ
    intro h
    have ht := hu (projection_mem x h) (projection_mem x k)
    simpa only [reconstructMap,Short.state,Short.shape,ContinuousLinearMap.comp_apply,
      projection_inner,projection_self (projection_mem _ _)] using ht
  change ((x.val,s x.val,reconstructMap σ w d v (s x.val) x.val p e κ),p) = _
  rw [heq]
  rfl

end ParabolicCurvature.Analysis.Polar
