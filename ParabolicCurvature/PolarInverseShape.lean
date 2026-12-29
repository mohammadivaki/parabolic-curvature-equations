import ParabolicCurvature.PolarReconstruct

/-! # The inverse shape operator in polar support coordinates -/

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

/-- The shape operator of the polar graph, expressed in the original angular frame. -/
def inverseShape (σ w v s h : ℝ) (x y p : Ambient n) (A : Endomorphism n) :
    Endomorphism n :=
  let Q := unfactor σ w v p
  (s*h*v/w^2) • Q.comp ((projection x).comp (A.comp ((projection y).comp Q)))

def inverseShapeJet (σ w v s h : ℝ) (x y p : Ambient n) (A : Endomorphism n) :
    Point n := ((x,1,inverseShape σ w v s h x y p A),0)

theorem inverseShape_apply (σ w v s h : ℝ) (x y p : Ambient n) (A : Endomorphism n)
    (k : Ambient n) :
    inverseShape σ w v s h x y p A k =
      (s*h*v/w^2) • unfactor σ w v p
        (projection x (A (projection y (unfactor σ w v p k)))) := by
  simp only [inverseShape,smul_apply,ContinuousLinearMap.comp_apply]

theorem inverseShape_inner (σ w v s h : ℝ) (x y p : Ambient n) (A : Endomorphism n)
    (k l : Ambient n) :
    ⟪k,inverseShape σ w v s h x y p A l⟫ =
      s*h*v/w^2 * ⟪projection x (unfactor σ w v p k),A (projection y (unfactor σ w v p l))⟫ := by
  rw [inverseShape_apply,real_inner_smul_right,← unfactor_symm,projection_inner]

theorem inverseShape_tangent (σ w v s h : ℝ) (y : Ambient n) (A : Endomorphism n)
    (hp : p ∈ Tangent x) (k : Ambient n) :
    inverseShape σ w v s h x.val y p A k ∈ Tangent x := by
  rw [inverseShape_apply]
  exact (Tangent x).smul_mem _ (unfactor_tangent _ _ _ hp (projection_mem _ _))

theorem secondMap_data_tangent (σ w d v : ℝ) (f : Ambient n → ℝ) (x : Directions n)
    {k : Ambient n} (hk : k ∈ Tangent x) :
    secondMap σ w d v (f x.val) (data f x.val).2 (data f x.val).1.2.2 k ∈ Tangent x := by
  rw [secondMap_apply]
  have hA : (data f x.val).1.2.2 k ∈ Tangent x := projection_mem x _
  have hp := slope_mem f x
  let T := Tangent x
  exact T.smul_mem _ (T.sub_mem (T.add_mem (T.smul_mem _ hk) (T.smul_mem _ hp))
    (T.smul_mem _ (T.sub_mem hA (T.smul_mem _ hk))))

theorem ext_tangent {k l : Ambient n} (hk : k ∈ Tangent x) (hl : l ∈ Tangent x)
    (he : ∀ a ∈ Tangent x, ⟪a,k⟫ = ⟪a,l⟫) : k = l := by
  apply ext_inner_left ℝ
  intro a
  simpa only [← projection_inner,projection_self hk,projection_self hl]
    using he _ (projection_mem x a)

theorem secondMap_state {f g : Ambient n → ℝ}
    (hH : ∀ a ∈ Tangent x, ∀ b ∈ Tangent x, ⟪a,(Short.state g x.val).2.2 b⟫ =
      v/w^2 * ⟪a,secondMap σ w d v (f x.val) (data f x.val).2 (data f x.val).1.2.2 b⟫)
    {k : Ambient n} (hk : k ∈ Tangent x) :
    (Short.state g x.val).2.2 k =
      (v/w^2) • secondMap σ w d v (f x.val) (data f x.val).2 (data f x.val).1.2.2 k := by
  refine ext_tangent (x:=x) (projection_mem x _)
    ((Tangent x).smul_mem _ (secondMap_data_tangent _ _ _ _ _ _ hk)) ?_
  intro a ha
  rw [real_inner_smul_right,hH a ha k hk]

theorem inverseShape_product (hw : 0 < w) (hv : 0 < v) (hv' : w^2*v^2 = w^2 + σ*⟪p,p⟫)
    (hp : p ∈ Tangent x)
    (hH : ∀ a ∈ Tangent x, H a = (v/w^2) • secondMap σ w d v r p B a)
    (hdual : ∀ a ∈ Tangent x, (h*s) • projection x.val (A (projection y.val (H a))) = a)
    {k : Ambient n} (hk : k ∈ Tangent x) :
    inverseShape σ w v s h x.val y.val p A (shapeMap σ w d v r p B k) = k := by
  have ht := factor_tangent σ w v hp hk
  have he := hdual _ ht
  rw [hH _ ht,map_smul,map_smul,map_smul,smul_smul,← mul_div_assoc,mul_comm h s] at he
  rw [inverseShape_apply,shapeMap,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    unfactor_factor hw hv hv',← map_smul,he,unfactor_factor hw hv hv']

theorem principalMap_eigen (κ : Fin n → ℝ) (he : Newton.Frame x.val e) (j : Fin n) :
    principalMap κ e (e j) = κ j • e j := by
  simp [principalMap_apply,he.orth]

theorem shapeMap_data_eigen {f : Ambient n → ℝ} (hf : Newton.Smooth f)
    (he : Newton.Frame x.val e)
    (hd : compression (shapeJet σ w d v (data f x.val)) e = Matrix.diagonal κ)
    (i : Fin n) :
    (shapeJet σ w d v (data f x.val)).1.2.2 (e i) = κ i • e i := by
  have ht : e i ∈ Tangent x := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (he.normal i)
  have hp := slope_mem f x
  have hk := factor_tangent σ w v hp ht
  refine ext_tangent (factor_tangent σ w v hp (secondMap_data_tangent σ w d v f x hk))
    ((Tangent x).smul_mem _ ht) ?_
  intro a ha
  rw [data_shape_inner hf he hd ha ht,principalMap_eigen κ he]

theorem inverseShape_eigen (hw : 0 < w) (hv : 0 < v) (hv' : w^2*v^2 = w^2 + σ*⟪p,p⟫)
    (hp : p ∈ Tangent x)
    (hH : ∀ a ∈ Tangent x, H a = (v/w^2) • secondMap σ w d v r p B a)
    (hdual : ∀ a ∈ Tangent x, (h*s) • projection x.val (A (projection y.val (H a))) = a)
    (he : Newton.Frame x.val e) (hκ : κ ∈ gammaPlus n)
    (hd : ∀ i, shapeMap σ w d v r p B (e i) = κ i • e i) (i : Fin n) :
    inverseShape σ w v s h x.val y.val p A (e i) = (κ i)⁻¹ • e i := by
  have ht : e i ∈ Tangent x := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (he.normal i)
  have hu := inverseShape_product hw hv hv' hp hH hdual ht
  rw [hd,map_smul] at hu
  exact (inv_smul_smul₀ (hκ i).ne' _).symm.trans (congrArg ((κ i)⁻¹ • ·) hu)

theorem inverseShape_diagonal (hw : 0 < w) (hv : 0 < v) (hv' : w^2*v^2 = w^2 + σ*⟪p,p⟫)
    (hp : p ∈ Tangent x)
    (hH : ∀ a ∈ Tangent x, H a = (v/w^2) • secondMap σ w d v r p B a)
    (hdual : ∀ a ∈ Tangent x, (h*s) • projection x.val (A (projection y.val (H a))) = a)
    (he : Newton.Frame x.val e) (hκ : κ ∈ gammaPlus n)
    (hd : ∀ i, shapeMap σ w d v r p B (e i) = κ i • e i) :
    compression (inverseShapeJet σ w v s h x.val y.val p A) e =
      Matrix.diagonal (fun i => (κ i)⁻¹) := by
  ext i j
  simp only [compression,Matrix.of_apply,inverseShapeJet,
    inverseShape_eigen hw hv hv' hp hH hdual he hκ hd,real_inner_smul_right,he.orth]
  by_cases hi : i = j <;> simp [hi,Ne.symm]

theorem inverseShape_principal (he : Newton.Frame x.val e)
    (hd : ∀ i, inverseShape σ w v s h x.val y.val p A (e i) = (κ i)⁻¹ • e i)
    {k : Ambient n} (hk : k ∈ Tangent x) :
    inverseShape σ w v s h x.val y.val p A k = principalMap (fun i => (κ i)⁻¹) e k := by
  have hex : ∑ i, ⟪e i,k⟫ • e i = k := (he.expansion k).trans (projection_self hk)
  rw [← hex]
  simp only [map_sum,map_smul,hd,principalMap_eigen _ he]

end ParabolicCurvature.Analysis.Polar
