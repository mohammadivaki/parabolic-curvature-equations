import ParabolicCurvature.CurvedShapeTangent

/-! # A spacelike orthonormal frame completed by the position and normal -/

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

theorem graph_nonnull (Q : Quadric Z) (A : Z.At s x) :
    Z.metric (Z.graph s x.val) (Z.graph s x.val) ≠ 0 := by
  intro hc
  rw [Geometry.graph, Q.chart, surface, ← map_smul, Q.metric, split_quad] at hc
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere,one_pow,mul_one] at hc
  have hn : m.σ ≠ 0 := by cases m <;> norm_num [CurvedLaw.σ]
  apply mul_ne_zero (pow_ne_zero 2 (Z.positive _ A.height).ne') hn
  linear_combination -(Z.θ (s x.val))^2 * Q.speed (s x.val) +
    (Z.θ (s x.val)*deriv Z.θ (s x.val) - Q.μ*Q.β (s x.val)*deriv Q.β (s x.val)) *
      Q.tangent (s x.val) + Q.μ*(deriv Q.β (s x.val))^2 * hc

def coordinate (Q : Quadric Z) (u : Ambient (n+1)) : Ambient (n+1) →ₗ[ℝ] ℝ where
  toFun := Z.metric u
  map_add' v w := by
    rw [Q.metric_symm, Q.metric_symm u v, Q.metric_symm u w]
    simpa using Q.metric_pair 1 1 v w u
  map_smul' c v := by
    rw [Q.metric_symm, Q.metric_symm u v]
    simpa using Q.metric_pair c 0 v 0 u

theorem coordinate_apply (Q : Quadric Z) (u v : Ambient (n+1)) :
    Q.coordinate u v = Z.metric u v := rfl

theorem metric_smul (Q : Quadric Z) (u v : Ambient (n+1)) (c : ℝ) :
    Z.metric u (c • v) = c * Z.metric u v := map_smul (Q.coordinate u) c v

theorem frame_ext (Q : Quadric Z) (A : Z.At s x) (d : Fin n → Tangent x)
    (hd : ∀ i j, Z.metric (fderiv ℝ (Z.graph s) x.val (d i).val)
      (fderiv ℝ (Z.graph s) x.val (d j).val) = if i = j then 1 else 0)
    {u v : Ambient (n+1)}
    (hg : Z.metric (Z.graph s x.val) u = Z.metric (Z.graph s x.val) v)
    (hn : Z.metric (Z.normal s x.val) u = Z.metric (Z.normal s x.val) v)
    (he : ∀ i, Z.metric (fderiv ℝ (Z.graph s) x.val (d i).val) u =
      Z.metric (fderiv ℝ (Z.graph s) x.val (d i).val) v) : u = v := by
  let X := Z.graph s x.val
  let N := Z.normal s x.val
  let E := fun i => fderiv ℝ (Z.graph s) x.val (d i).val
  have hX (i) : Z.metric X (E i) = 0 := Q.graph_derivative_perp A (d i).prop
  have hN (i) : Z.metric N (E i) = 0 := A.orthogonal (d i).prop
  have hX' (i) : Z.metric (E i) X = 0 := (Q.metric_symm _ _).trans (hX i)
  have hN' (i) : Z.metric (E i) N = 0 := (Q.metric_symm _ _).trans (hN i)
  have hXN : Z.metric X N = 0 := Q.graph_perp s x
  have hNX : Z.metric N X = 0 := (Q.metric_symm _ _).trans hXN
  have hXX : Z.metric X X ≠ 0 := Q.graph_nonnull A
  have hNN : Z.metric N N ≠ 0 := A.unit ▸ (by cases m <;> norm_num [CurvedLaw.σ])
  let L : Ambient (n+1) →ₗ[ℝ] (Fin n → ℝ) × ℝ × ℝ :=
    (LinearMap.pi fun i => Q.coordinate (E i)).prod ((Q.coordinate X).prod (Q.coordinate N))
  have hr : Module.finrank ℝ (Ambient (n+1)) =
      Module.finrank ℝ ((Fin n → ℝ) × ℝ × ℝ) := by
    simp [Ambient,Module.finrank_prod]
  have hsurj : Function.Surjective L := by
    rintro ⟨r,c,b⟩
    let w := (∑ i, r i • E i) + (c / Z.metric X X) • X + (b / Z.metric N N) • N
    refine ⟨w,?_⟩
    change (∀ i j, Z.metric (E i) (E j) = if i = j then 1 else 0) at hd
    refine Prod.ext (funext fun j => ?_) (Prod.ext ?_ ?_)
    · simp [w,L,map_sum,map_smul,coordinate_apply,hX',hN',hd]
    · change Q.coordinate X w = c
      simp only [w,map_add,map_sum,map_smul]
      simp [coordinate_apply,hX,hXN,div_mul_cancel₀ _ hXX]
    · change Q.coordinate N w = b
      simp only [w,map_add,map_sum,map_smul]
      simp [coordinate_apply,hN,hNX,div_mul_cancel₀ _ hNN]
  have hinj : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mpr hsurj
  exact hinj (Prod.ext (funext he) (Prod.ext hg hn))

end Quadric

end ParabolicCurvature.Analysis.Polar
