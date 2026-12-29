import ParabolicCurvature.Euclidean
import ParabolicCurvature.Analysis.Jets
import ChristoffelMinkowski.LabelFlowGeometry
import ChristoffelMinkowski.NewtonDensity

/-! # From a stationary support equation to the embedded hypersurface

The support Hessian and the differential of the inverse Gauss map are
identified in orthonormal tangent frames. We order radii only pointwise.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open scoped RealInnerProductSpace
open InnerProductSpace

namespace Analysis
variable {n : ℕ} {s : Ambient n → ℝ} {Ω : Set (Point n)}

def position (z : Point n) := z.1.2.1 • z.1.1 +
  (‖z.1.1‖^2 • z.2 - ⟪z.1.1,z.2⟫ • z.1.1)

theorem position_data (s : Ambient n → ℝ) (x : Directions n) :
    position (data s x.val) = s x.val • x.val + (data s x.val).2 := by
  have ht : ⟪x.val,(data s x.val).2⟫ = 0 := Newton.project_normal (unit_norm x) _
  change s x.val • x.val + (‖x.val‖^2 • (data s x.val).2 -
    ⟪x.val,(data s x.val).2⟫ • x.val) = _
  rw [ht,zero_smul,sub_zero,unit_norm,one_pow,one_smul]

theorem position_ne_zero {z : Point n} (hn : z.1.1 ≠ 0) (hs : 0 < z.1.2.1) :
    position z ≠ 0 := by
  intro he
  have hh := congrArg (fun y => ⟪z.1.1, y⟫) he
  simp only [position,inner_add_right,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,inner_zero_right] at hh
  have hp := mul_pos hs (pow_pos (norm_pos_iff.mpr hn) 2)
  linarith

def Radii (z : Point n) (r : Fin n → ℝ) : Prop :=
  r ∈ gammaPlus n ∧ ∃ e : Fin n → Ambient n, Newton.Frame z.1.1 e ∧
    (fun i j => ⟪e i,z.1.2.2 (e j)⟫) = Newton.diag r

def StrictJet (z : Point n) : Prop :=
  0 < z.1.2.1 ∧ ∀ v : Directions n, ⟪z.1.1,v.val⟫ = 0 → 0 < ⟪v.val,z.1.2.2 v.val⟫

theorem principal_radii (hs : Newton.Smooth s) (u : Directions n)
    (h : StrictJet (data s u.val)) :
    ∃ r, PrincipalRadii (fun v => s v.val) u r := by
  obtain ⟨r,e,he⟩ := diagonalize_radius hs u
  refine ⟨r,?_,e,?_⟩
  · intro i
    let v : Directions n := ⟨e i, by rw [Metric.mem_sphere, dist_zero_right]; exact e.norm_eq_one i⟩
    have ho : ⟪u.val,v.val⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e i).prop
    have hi : 0 < ⟪v.val,(Short.state s u.val).2.2 v.val⟫ := h.2 v ho
    rw [Short.state_form _ _ _ _ ho ho] at hi
    have hf : Newton.form s u.val v.val v.val = WeakLimit.radius s u v.val := by
      rw [Newton.form, WeakLimit.radius, real_inner_self_eq_norm_sq,
        unit_norm, one_pow]
      ring
    have hv := hi.trans_eq (hf.trans (he (e i) (e.norm_eq_one i)))
    simpa only [e.inner_eq_ite, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0),
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hv
  · intro v ho
    have hn : ‖tangentVector u v ho‖ = 1 := unit_norm v
    rw [← he (tangentVector u v ho) hn]
    exact WeakLimit.hasRadius_ambient u v ho (hs u)

theorem support_model (hs : Newton.Smooth s) (h : ∀ u : Directions n, StrictJet (data s u.val)) :
    ∃ B : WeakLimit.Support (Ambient n) n, B.s = s ∧ B.Strict := by
  choose r hr using fun u => principal_radii hs u (h u)
  let B : WeakLimit.Support (Ambient n) n := {
    s := s
    smooth := hs
    positive := fun u => (h u).1
    radii := fun u => r u ∘ Tuple.sort (r u)
    ordered := fun u => Tuple.monotone_sort _
    principal := fun u => ((hr u).reorder (Tuple.sort _)).2 }
  exact ⟨B,rfl,fun u _ => (hr u).1 _⟩

variable (B : WeakLimit.Support (Ambient n) n)

theorem data_radii (hb : B.Strict) (u : Directions n) :
    Radii (data B.s u.val) (B.radii u) := by
  have hp : PrincipalRadii (fun v => B.s v.val) u (B.radii u) :=
    ⟨hb u,B.principal u⟩
  obtain ⟨e,he,hf⟩ := Newton.principal_form B.smooth hp
  refine ⟨hb u,e,he,?_⟩
  rw [← hf]
  funext i j
  exact Short.state_form B.s _ _ _ (he.normal i) (he.normal j)

theorem data_position (u : Directions n) :
    position (data B.s u.val) = B.gauss u.val := by
  have hr (L : Ambient n →L[ℝ] ℝ) : Newton.raise L = (toDual ℝ (Ambient n)).symm L := by
    refine ext_inner_left ℝ fun v => ?_
    rw [Newton.raise_inner,real_inner_comm,toDual_symm_apply]
  rw [position_data]
  simp only [data,slope,Short.state,Short.projection_apply,Short.raiseL_apply,
    Newton.project,Newton.raise_inner,WeakLimit.Support.gauss,WeakLimit.Support.sphericalGradient]
  rw [hr]

def fromSupport (hb : B.Strict) : EuclideanSurface n where
  X := B.gauss
  κ := fun u i => (B.radii u i)⁻¹
  regular := B.gauss_smooth
  embedded := fun x hx y hy he =>
    congrArg Subtype.val (B.embedding_injective hb (a₁:=⟨x,hx⟩) (a₂:=⟨y,hy⟩) he)
  pos := fun u => (B.positive u).trans_eq (B.gauss_normal u).symm
  strictlyConvex := fun u i => inv_pos.mpr (hb _ _)
  principal := by
    intro u
    refine ⟨Newton.basis B u,fun i => ?_⟩
    rw [inv_inv]
    exact congrArg Subtype.val (B.dGauss_eigen u i)

theorem fromSupport_s (hb : B.Strict) (u : Directions n) : (fromSupport B hb).s u = B.s u.val :=
  B.gauss_normal u

end Analysis
end ParabolicCurvature
