import ParabolicCurvature.EvolutionEuclidean
import ParabolicCurvature.EvolutionSign
import ParabolicCurvature.EvolutionGlobalPower

/-! # The estimates along a motion starting at the inner sphere -/
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Evolution

variable {n : ℕ} {a b C ε : ℝ} {P : PrescribedData n}

variable {M U : Type} [TopologicalSpace M] [NormedAddCommGroup U]
    [NormedSpace ℝ U] {F : (Fin n → ℝ) → ℝ}

namespace Slab

variable {S : Slab M U (Ambient n) F}

theorem Annulus.initial_speed (h : S.Annulus P a b) (h₁ : Assumption31i F)
    (hp : EuclideanData P a b) {x : M}
    (hX : (S.chart x).X (S.chart x).z = a • (S.chart x).N (S.chart x).z)
    (hκ : ∀ i, S.κ x i = a⁻¹) : 0 ≤ S.speedValue x := by
  let u : Directions n := ⟨(S.chart x).N (S.chart x).z,
    Metric.mem_sphere.mpr (by rw [dist_zero_right,h.unit_normal])⟩
  have hs : (S.radial x).s (S.chart x).z = a := by
    rw [Chart.Radial.s,h.riemannian,one_mul,Chart.Radial.W,h.origin,
      Chart.Radial.theta,h.flat,ite_eq_left rfl,one_smul,zero_add,hX,map_smul,app_smul,
      (S.frame x).unit.self_of_nhds,h.riemannian,mul_one]
  have hv : S.g x = -P (a,a • u.val,u.val) := by
    rw [h.value,args,hs,hX]
    exact phi_eq u
  have hf : F (S.κ x) = n/a := by
    rw [funext hκ,value_const h₁ (inv_pos.mpr hp.inner),div_eq_mul_inv,mul_comm]
  have hz : ‖a • u.val‖ ∈ Icc a b := by
    rw [norm_smul,unit_norm,mul_one,Real.norm_eq_abs,abs_of_pos hp.inner]
    exact ⟨le_rfl,hp.order.le⟩
  have hh := (le_inv_comm₀ (div_pos h₁.dimension_pos hp.inner)
    (hp.positive a hp.inner _ hz u)).mp (hp.lower u)
  rw [speedValue,velocity,Curvature.speed,Function.comp_apply,h.outer,S.value,hf]
  change 0 ≤ S.g x - -(n/a)⁻¹
  rw [hv]
  linarith

theorem Annulus.euclidean [CompactSpace M] (h : S.Annulus P a b)
    (T : Timed S) (h₁ : Assumption31i F) (hp : EuclideanData P a b)
    (hX : ∀ x ∈ S.initial, (S.chart x).X (S.chart x).z = a • (S.chart x).N (S.chart x).z)
    (hκ : ∀ x ∈ S.initial, ∀ i, S.κ x i = a⁻¹) : S.Euclidean P a b := by
  have he (x : M) : 0 ≤ (S.speed x).prime := by
    have hu : 0 < (S.speed x).value (S.chart x).z :=
      (S.value x).symm ▸ h₁.positive _ (S.convex x)
    rw [(outer_inverse (h.outer x) hu).2.1]
    exact sq_nonneg _
  exact ⟨h,expanding T h₁ he (fun x hx => h.initial_speed h₁ hp (hX x hx) (hκ x hx))⟩

/-- Uniform two-sided curvature bounds on all compact subintervals
on which the motion is smooth and strictly convex in the annulus. -/
theorem annulus_estimate (h₁ : Assumption31i F) (h₂ : Assumption31ii F)
    (hp : EuclideanData P a b) :
    ∃ ℓ L : ℝ, 0 < ℓ ∧ 0 < L ∧
      ∀ {W D : Type} [TopologicalSpace W] [CompactSpace W]
      [NormedAddCommGroup D] [NormedSpace ℝ D] (T : Slab W D (Ambient n) F),
      T.Annulus P a b → Timed T →
      (∀ x ∈ T.initial, (T.chart x).X (T.chart x).z = a • (T.chart x).N (T.chart x).z) →
      (∀ x ∈ T.initial, ∀ i, T.κ x i = a⁻¹) →
      ∀ x i, ℓ ≤ T.κ x i ∧ T.κ x i ≤ L := by
  obtain ⟨ℓ,L,hℓ,hL,hest⟩ := round_estimate_3_2 h₁ h₂ hp
  refine ⟨ℓ,L,hℓ,hL,?_⟩
  intro W D _ _ _ _ T h ht hX hκ
  exact hest T (h.euclidean ht h₁ hp hX hκ) hκ

end Slab

end ParabolicCurvature.Evolution
