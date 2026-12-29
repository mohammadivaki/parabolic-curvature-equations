import ParabolicCurvature.CurvedShapeFrame
import ParabolicCurvature.PolarShape
import ParabolicCurvature.PolarEigen

/-! # Principal curvatures of an arbitrary admissible radial graph -/

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis.Polar

open InnerProductSpace Real RoundSphere ParabolicCurvature.Evolution

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

variable {n : ℕ} {a b : ℝ} {m : CurvedLaw} {s : Ambient n → ℝ}
    {x : Directions n} {Z : Geometry n m a b} {h k : Ambient n}

namespace Quadric

theorem gradient_of_data (s : Ambient n → ℝ) (x : Directions n) :
    (data s x.val).2 = grad s x.val := by
  have he : Newton.raise (fderiv ℝ s x.val) =
      (toDual ℝ (Ambient n)).symm (fderiv ℝ s x.val) := by
    refine ext_inner_left ℝ fun v => ?_
    rw [Newton.raise_inner,real_inner_comm,toDual_symm_apply]
  change Short.projection x.val (Short.raiseL n (fderiv ℝ s x.val)) = _
  rw [Short.projection_apply,Short.raiseL_apply,Newton.project,Newton.raise_inner,he,
    grad,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,one_smul]

private theorem forms_symmetric (A : Z.At s x) (hh : h ∈ Tangent x) (hk : k ∈ Tangent x) :
    ⟪h,(data s x.val).1.2.2 k⟫ = ⟪k,(data s x.val).1.2.2 h⟫ := by
  have hh' := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hh
  have hk' := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hk
  rw [data,Short.state_form s x.val h k hh' hk',Short.state_form s x.val k h hk' hh',
    Newton.form,Newton.form,real_inner_comm h k,A.smooth.isSymmSndFDerivAt (by simp) h k]

theorem normal_derivative_symmetric (Q : Quadric Z) (A : Z.At s x)
    (hh : h ∈ Tangent x) (hk : k ∈ Tangent x) :
    Z.metric (fderiv ℝ (Z.normal s) x.val h) (fderiv ℝ (Z.graph s) x.val k) =
    Z.metric (fderiv ℝ (Z.normal s) x.val k) (fderiv ℝ (Z.graph s) x.val h) := by
  apply mul_left_cancel₀ A.pos.ne'
  rw [Q.second_form A hh hk,Q.second_form A hk hh,forms_symmetric A hh hk,
    real_inner_comm h k]
  ring

theorem shape_inner (Q : Quadric Z) (A : Z.At s x) (hh : h ∈ Tangent x)
    (hk : k ∈ Tangent x) :
    let w := Z.θ (s x.val)
    let v := Z.tilt s x.val
    let P := factor m.σ w v (grad s x.val)
    let z := shapeJet m.σ w (deriv Z.θ (s x.val)) v (data s x.val)
    ⟪h,z.1.2.2 k⟫ = Z.metric (fderiv ℝ (Z.normal s) x.val (P h))
      (fderiv ℝ (Z.graph s) x.val (P k)) := by
  intro w v P z
  have h₁ : P h ∈ Tangent x := factor_tangent _ _ _ (grad_tangent _ _) hh
  have h₂ : P k ∈ Tangent x := factor_tangent _ _ _ (grad_tangent _ _) hk
  change ⟪h,shapeMap m.σ w (deriv Z.θ (s x.val)) v (s x.val)
    (data s x.val).2 (data s x.val).1.2.2 k⟫ = _
  rw [gradient_of_data,shapeMap_inner,secondMap_inner,div_eq_iff A.pos.ne',mul_comm _ v]
  exact (Q.second_form A h₁ h₂).symm

theorem shape_frame (Q : Quadric Z) (A : Z.At s x) {e : Fin n → Ambient n}
    (he : Newton.Frame x.val e) (i j : Fin n) :
    let w := Z.θ (s x.val)
    let v := Z.tilt s x.val
    let P := factor m.σ w v (grad s x.val)
    let z := shapeJet m.σ w (deriv Z.θ (s x.val)) v (data s x.val)
    compression z e i j = Z.metric (fderiv ℝ (Z.normal s) x.val (P (e i)))
      (fderiv ℝ (Z.graph s) x.val (P (e j))) := by
  intro w v P z
  have ht (l) : e l ∈ Tangent x :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (he.normal l)
  have hp (l) : P (e l) ∈ Tangent x := factor_tangent _ _ _ (grad_tangent _ _) (ht l)
  rw [compression,Matrix.of_apply,Q.shape_inner A (ht i) (ht j),Q.shape_inner A (ht j) (ht i),
    Q.normal_derivative_symmetric A (hp j) (hp i)]
  ring

theorem principal_at (Q : Quadric Z) (A : Z.At s x)
    (hd : shapeJet m.σ (Z.θ (s x.val)) (deriv Z.θ (s x.val))
      (Z.tilt s x.val) (data s x.val) ∈ rootDomain n) :
    let z := shapeJet m.σ (Z.θ (s x.val)) (deriv Z.θ (s x.val))
      (Z.tilt s x.val) (data s x.val)
    ∃ d : Fin n → Tangent x,
    (∀ i j, Z.metric (fderiv ℝ (Z.graph s) x.val (d i).val)
      (fderiv ℝ (Z.graph s) x.val (d j).val) = if i = j then 1 else 0) ∧
    ∀ i, fderiv ℝ (Z.normal s) x.val (d i).val =
      eigen z i • fderiv ℝ (Z.graph s) x.val (d i).val := by
  intro z
  obtain ⟨_,_,e,he,hc⟩ := eigen_frame hd
  have hu : unitNormal z = x.val := by
    change ‖x.val‖⁻¹ • x.val = x.val
    rw [norm_eq_of_mem_sphere,inv_one,one_smul]
  change Newton.Frame (unitNormal z) e at he
  rw [hu] at he
  have ht (i) : e i ∈ Tangent x :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (he.normal i)
  let P := factor m.σ (Z.θ (s x.val)) (Z.tilt s x.val) (grad s x.val)
  let d : Fin n → Tangent x := fun i =>
    ⟨P (e i),factor_tangent _ _ _ (grad_tangent _ _) (ht i)⟩
  have hd' (i j) : Z.metric (fderiv ℝ (Z.graph s) x.val (d i).val)
      (fderiv ℝ (Z.graph s) x.val (d j).val) = if i = j then 1 else 0 :=
    (A.metric_frame (ht i) (ht j)).trans (he.orth i j)
  refine ⟨d,hd',fun i => ?_⟩
  obtain ⟨hg,hn⟩ := Q.normal_tangent A (d i).prop
  apply Q.frame_ext A d hd'
  · rw [hg,Q.metric_smul,Q.graph_derivative_perp A (d i).prop,mul_zero]
  · rw [hn,Q.metric_smul,A.orthogonal (d i).prop,mul_zero]
  intro j
  have hij : Z.metric (fderiv ℝ (Z.normal s) x.val (d i).val)
      (fderiv ℝ (Z.graph s) x.val (d j).val) = Matrix.diagonal (eigen z) i j :=
    (Q.shape_frame A he i j).symm.trans (congrArg (fun M => M i j) hc)
  rw [Q.metric_symm,hij,Q.metric_smul,hd',Matrix.diagonal_apply]
  by_cases h : i = j <;> simp [h,eq_comm]

variable {F : (Fin n → ℝ) → ℝ} {R : RadialEquation F m}

/-- The eigenvalues selected in the scalar equation act on the differential
of the graph in a metric orthonormal frame. -/
theorem principal_of_data (Q : Quadric Z) (ht : Z.Tilt R)
    (hshape : ∀ s : Ambient n → ℝ, Newton.Smooth s → ∀ x : Directions n,
      data s x.val ∈ R.Ω → s x.val ∈ Icc a b →
      let z := data s x.val
      let S := shapeJet m.σ (Z.θ z.1.2.1) (deriv Z.θ z.1.2.1) (R.v z) z
      S ∈ rootDomain n ∧ R.κ z = eigen S) : Z.Principal R := by
  intro s hs x hz hr
  have A := Geometry.At.of_jet ht hs hz hr
  have hv := Geometry.At.tilt_eq ht hs hz hr
  obtain ⟨hd,hκ⟩ := hshape s hs x hz hr
  rw [hκ,← hv]
  exact Q.principal_at A (by rw [hv]; exact hd)

theorem principal (Q : Quadric Z) (ht : Z.Tilt R)
    (hd : ∀ z ∈ R.Ω,
      shapeJet m.σ (Z.θ z.1.2.1) (deriv Z.θ z.1.2.1) (R.v z) z ∈ rootDomain n)
    (hκ : ∀ z ∈ R.Ω,
      R.κ z = eigen (shapeJet m.σ (Z.θ z.1.2.1) (deriv Z.θ z.1.2.1) (R.v z) z)) :
    Z.Principal R :=
  Q.principal_of_data ht (fun _ _ _ hz _ => ⟨hd _ hz,hκ _ hz⟩)

end Quadric

/-- In the spherical model the ambient metric is the Euclidean inner product. -/
theorem spherical_orthonormal {F : (Fin n → ℝ) → ℝ} {R : RadialEquation F .riemannian}
    {ha : 0 < a} {hb : b < π / 2} (hκ : (spherical n ha hb).Principal R)
    (s : Ambient n → ℝ) (hs : Newton.Smooth s) (x : Directions n)
    (hz : data s x.val ∈ R.Ω) (hr : s x.val ∈ Icc a b) :
    let Z := spherical n ha hb
    ∃ d : Fin n → Tangent x, Orthonormal ℝ (fun i => fderiv ℝ (Z.graph s) x.val (d i).val) ∧
      ∀ i, fderiv ℝ (Z.normal s) x.val (d i).val =
        R.κ (data s x.val) i • fderiv ℝ (Z.graph s) x.val (d i).val := by
  intro Z
  obtain ⟨d,hd,he⟩ := hκ s hs x hz hr
  refine ⟨d,orthonormal_iff_ite.mpr (fun i j => ?_),he⟩
  simpa only [Z,spherical,warped,quad,sub_self,zero_mul,add_zero] using hd i j

end ParabolicCurvature.Analysis.Polar
