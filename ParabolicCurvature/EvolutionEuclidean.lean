import ParabolicCurvature.EvolutionCompact
import ParabolicCurvature.EvolutionDataBound
import ParabolicCurvature.EvolutionGlobal

/-! # The estimates of Theorem 3.2 in the Euclidean annulus -/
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

/-- The support and position bounds are the height estimates. -/
structure Annulus (S : Slab M U (Ambient n) F) (P : PrescribedData n) (a b : ℝ) : Prop where
  flat : ∀ x, (S.chart x).K = 0
  riemannian : ∀ x, (S.chart x).σ = 1
  metric : ∀ x v w, (S.chart x).B v w = ⟪v,w⟫
  origin : ∀ x, (S.radial x).b = 0
  support : ∀ x, (S.radial x).s (S.chart x).z ∈ Icc a b
  position : ∀ x, ‖(S.chart x).X (S.chart x).z‖ ∈ Icc a b
  formula : ∀ x, (S.datum x).φ = phi P
  outer : ∀ x, (S.speed x).Φ = fun y => -y⁻¹

/-- The normal speed is nonnegative along the motion from a lower barrier. -/
structure Euclidean (S : Slab M U (Ambient n) F) (P : PrescribedData n) (a b : ℝ) : Prop
    extends S.Annulus P a b where
  expanding : ∀ x, 0 ≤ velocity (S.datum x) (S.speed x) (S.chart x).z

namespace Annulus

variable (h : S.Annulus P a b)
include h

theorem unit_normal (x : M) : ‖(S.chart x).N (S.chart x).z‖ = 1 := by
  have he := (S.frame x).unit.self_of_nhds
  rw [h.metric,h.riemannian,real_inner_self_eq_norm_sq] at he
  nlinarith [norm_nonneg ((S.chart x).N (S.chart x).z)]

theorem unit_tangent (x : M) (i : Fin n) : ‖(S.chart x).E i‖ = 1 := by
  have he := (S.frame x).basis i i
  simp only [h.metric,Chart.δ,ite_true,real_inner_self_eq_norm_sq] at he
  nlinarith [norm_nonneg ((S.chart x).E i)]

theorem range (x : M) :
    args (S.radial x) (S.chart x).z ∈ rangeSet n a b :=
  ⟨h.support x,h.position x,Metric.mem_sphere.mpr (by rw [dist_zero_right]; exact h.unit_normal x)⟩

theorem rho_le (x : M) (i : Fin n) : |(S.radial x).rho i| ≤ b := by
  rw [Chart.Radial.rho,h.riemannian,one_mul,h.metric,Chart.Radial.W,h.origin,
    Chart.Radial.theta,h.flat,ite_eq_left rfl,one_smul,zero_add]
  exact (abs_real_inner_le_norm _ _).trans (by rw [h.unit_tangent,mul_one]; exact (h.position x).2)

theorem value (x : M) : S.g x = phi P (args (S.radial x) (S.chart x).z) := by
  rw [g,Datum.value,Function.comp_apply,h.formula]

end Annulus

namespace Euclidean

variable (h : S.Euclidean P a b)
include h

theorem speed_bound (h₁ : Assumption31i F) (hp : EuclideanData P a b) (x : M) :
    F (S.κ x) ≤ (-S.g x)⁻¹ := by
  have hu := h.expanding x
  rw [velocity,Curvature.speed,Function.comp_apply,h.outer,S.value] at hu
  have hh : S.g x < 0 := (h.value x).trans_lt (phi_neg hp (h.range x))
  rw [le_inv_comm₀ (h₁.positive (S.κ x) (S.convex x)) (neg_pos.mpr hh)]
  change 0 ≤ S.g x - -(F (S.κ x))⁻¹ at hu
  linarith

end Euclidean
/-- The constants depend only on F, P, the inner and outer radii and
the initial trace bound. In particular they are independent of the time
interval, the compact parameter space and the chosen graph coordinates. -/
theorem estimate_3_2_euclidean (h₁ : Assumption31i F) (h₂ : Assumption31ii F)
    (hp : EuclideanData P a b) (A : ℝ) :
    ∃ ℓ L : ℝ, 0 < ℓ ∧ 0 < L ∧
      ∀ {W D : Type} [TopologicalSpace W] [CompactSpace W]
      [NormedAddCommGroup D] [NormedSpace ℝ D] (T : Slab W D (Ambient n) F),
      T.Euclidean P a b → (∀ x ∈ T.initial, T.B x ≤ A) →
      ∀ x i, ℓ ≤ T.κ x i ∧ T.κ x i ≤ L := by
  obtain ⟨ε,hε,hxx⟩ := uniform_strict hp
  obtain ⟨C,hC,hb⟩ := phi_bounds hp
  let R := max 1 b
  let E := max C (4 * (C*R*R))
  have hE : C ≤ E := le_max_left _ _
  have ht := inv_pos.mpr (traceLimit_pos n A ε E)
  obtain ⟨L,hL,hup⟩ := h₂.upper_curvature h₁ ht hC
  refine ⟨_,L,ht,hL,?_⟩
  intro W D _ _ _ _ T h h₀
  have hh (x : W) (i : Fin n) : (T.datum x).linearPart i ≤ E ∧
      (T.datum x).constantPart i ≤ E := by
    have hs : |(T.radial x).s (T.chart x).z| ≤ R := by
      rw [abs_of_pos (hp.inner.trans_le (h.support x).1)]
      exact le_max_of_le_right (h.support x).2
    have hx := (hb _ (h.range x)).2.2
    have he (d : Datum (T.radial x)) (hd : d.φ = phi P) :=
      data_bound (d:=d) (h.flat x) (h.riemannian x) (h.unit_normal x)
        i (h.unit_tangent x i) (le_max_left 1 b) hs
        (le_max_of_le_right (h.rho_le x i))
        (by rw [hd]; exact hx.1 : ‖fderiv ℝ d.φ (args (T.radial x) (T.chart x).z)‖ ≤ C)
        (by rw [Datum.H,hd]; exact hx.2)
    exact ⟨le_max_of_le_right (he _ (h.formula x)).1,le_max_of_le_right (he _ (h.formula x)).2⟩
  have hi : T.InverseData ε E := by
    refine ⟨h.outer,?_,fun x i => (hh x i).1,fun x i => (hh x i).2,?_⟩
    · intro x
      rw [h.value x]
      exact (hb _ (h.range x)).1.trans hE
    intro x i
    rw [h.flat,zero_mul,zero_add,Datum.xx,Datum.H,h.formula]
    exact hxx _ (h.range x) ((T.chart x).E i)
      (by rw [Metric.mem_sphere,dist_zero_right,h.unit_tangent])
  have hl := T.lemma_5_2_nonpos h₁ h₂ (fun x => (h.flat x).le)
    h.riemannian hε (hC.le.trans hE) hi h₀
  intro x i
  have hv := h.speed_bound h₁ hp x
  rw [h.value] at hv
  exact ⟨hl x i,hup _ (hl x) (hv.trans (hb _ (h.range x)).2.1) i⟩

theorem round_initial (h₀ : ∀ x ∈ S.initial, ∀ i, S.κ x i = a⁻¹) :
    ∀ x ∈ S.initial, S.B x ≤ n*a := by
  intro x hx
  simp [S.B_eq,h₀ x hx]

theorem round_estimate_3_2 (h₁ : Assumption31i F) (h₂ : Assumption31ii F)
    (hp : EuclideanData P a b) :
    ∃ ℓ L : ℝ, 0 < ℓ ∧ 0 < L ∧
      ∀ {W D : Type} [TopologicalSpace W] [CompactSpace W]
      [NormedAddCommGroup D] [NormedSpace ℝ D] (T : Slab W D (Ambient n) F),
      T.Euclidean P a b → (∀ x ∈ T.initial, ∀ i, T.κ x i = a⁻¹) →
      ∀ x i, ℓ ≤ T.κ x i ∧ T.κ x i ≤ L := by
  obtain ⟨ℓ,L,hℓ,hL,hest⟩ := estimate_3_2_euclidean h₁ h₂ hp (n*a)
  refine ⟨ℓ,L,hℓ,hL,?_⟩
  intro W D _ _ _ _ T h h₀
  exact hest T h (round_initial h₀)

end Slab
end ParabolicCurvature.Evolution
