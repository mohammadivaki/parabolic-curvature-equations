import ParabolicCurvature.EvolutionCurvedCompact

/-! # Uniform estimates for the coefficients of the trace equation -/
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Evolution

open RoundSphere

variable {n : ℕ} {a b C ε : ℝ} {F : (Fin n → ℝ) → ℝ}

variable {M U : Type} [TopologicalSpace M] [NormedAddCommGroup U]
    [NormedSpace ℝ U] {φ : SphericalDatum n}

namespace Slab

variable {S : Slab M U (Ambient (n+1)) F} {Z : Zone n}

namespace Curved

variable (h : S.Curved Z φ)
include h

theorem unit_normal (x : M) : (S.chart x).N (S.chart x).z ∈ Z.unit := by
  constructor
  · rw [← h.metric x,(S.frame x).unit.self_of_nhds,h.riemannian]
  have hv := h.normal x
  rw [(S.frame x).sym,h.north,h.metric,quad_pole] at hv
  rw [← one_mul |axial _|,← Z.abs,← abs_mul,hv,abs_neg,abs_of_pos (h.orientation x)]
  exact h.support_le x

theorem rho_eq (x : M) (i : Fin n) : Z.rho ((S.chart x).E i) = (S.radial x).rho i := by
  have hv := h.tangent x i
  rw [(S.frame x).sym,h.north,h.metric,quad_pole] at hv
  rw [Zone.rho,hv,neg_neg]

theorem unit_tangent (x : M) (i : Fin n) : (S.chart x).E i ∈ Z.unit := by
  constructor
  · rw [← h.metric x,(S.frame x).basis]; simp [Chart.δ]
  have hv := h.tangent x i
  rw [(S.frame x).sym,h.north,h.metric,quad_pole] at hv
  rw [← one_mul |axial _|,← Z.abs,← abs_mul,hv,abs_neg]
  exact h.rho_le x i

theorem arguments [CompactSpace M] (h₀ : ∀ x ∈ S.initial, S.support x = Z.m) (x : M) :
    args (S.radial x) (S.chart x).z ∈ Z.arguments :=
  ⟨h.lemma_5_1 h₀ x,h.position x,h.unit_normal x⟩

theorem evaluation [CompactSpace M] (h₀ : ∀ x ∈ S.initial, S.support x = Z.m)
    (x : M) (i : Fin n) :
    (args (S.radial x) (S.chart x).z,(S.chart x).E i) ∈ Z.evaluations := by
  refine ⟨h.arguments h₀ x,h.unit_tangent x i,?_⟩
  rw [← h.metric x]
  exact ((S.frame x).radialE (h.ne x) i).self_of_nhds

theorem value (x : M) : S.g x = φ (args (S.radial x) (S.chart x).z) := by
  rw [g,Datum.value,Function.comp_apply,h.formula]

theorem spatial (x : M) (i : Fin n) :
    (S.chart x).K * S.g x + (S.datum x).xx i =
      Z.spatial φ (args (S.radial x) (S.chart x).z,(S.chart x).E i) := by
  rw [h.K,h.value,Datum.xx,Datum.H,h.formula]
  rfl

theorem linear (x : M) (i : Fin n) :
    (S.datum x).linearPart i =
      Z.linear φ (args (S.radial x) (S.chart x).z,(S.chart x).E i) := by
  rw [Datum.linearPart,h.riemannian,one_mul,one_mul,h.K,
    show (S.radial x).theta (S.chart x).z = _ from h.theta_eq x]
  simp only [Zone.linear,args,h.rho_eq,Datum.ds,D,Datum.dx,Datum.dn,Datum.H,h.formula]
  rfl

theorem constant (x : M) (i : Fin n) :
    (S.datum x).constantPart i =
      Z.constant φ (args (S.radial x) (S.chart x).z,(S.chart x).E i) := by
  rw [Datum.constantPart,h.riemannian,one_mul]
  simp only [Zone.constant,args,h.rho_eq,Datum.ds,D,Datum.yy,Datum.H,h.formula]
  rfl

theorem drift (x : M) (i : Fin n) :
    D ((S.chart x).e i) (S.radial x).theta (S.chart x).z * (S.datum x).drift i =
      Z.drift φ (args (S.radial x) (S.chart x).z,(S.chart x).E i) := by
  rw [h.tangent_derivative]
  simp only [Zone.drift,h.rho_eq,Datum.drift,Datum.ds,D,Datum.dn,h.formula]
  rfl

variable [CompactSpace M]

theorem speed_bound (T : Timed S) (h₁ : Assumption31i F) (hp : Z.Data φ)
    (h₀ : ∀ x ∈ S.initial, S.support x = Z.m)
    (hv : ∀ x ∈ S.initial, 0 ≤ S.speedValue x) (x : M) :
    F (S.κ x) ≤ (-S.g x)⁻¹ := by
  have he (y : M) : 0 ≤ (S.speed y).prime := by
    have hu : 0 < (S.speed y).value (S.chart y).z :=
      (S.value y).symm ▸ h₁.positive _ (S.convex y)
    rw [(outer_inverse (h.outer y) hu).2.1]
    exact sq_nonneg _
  have hu := expanding T h₁ he hv x
  rw [speedValue,velocity,Curvature.speed,Function.comp_apply,h.outer,S.value] at hu
  have hh : S.g x < 0 := (h.value x).trans_lt (hp.negative _ (h.arguments h₀ x))
  rw [le_inv_comm₀ (h₁.positive (S.κ x) (S.convex x)) (neg_pos.mpr hh)]
  change 0 ≤ S.g x - -(F (S.κ x))⁻¹ at hu
  linarith

theorem estimates (T : Timed S) (h₁ : Assumption31i F) (hp : Z.Data φ)
    (h₀ : ∀ x ∈ S.initial, S.support x = Z.m)
    (hv : ∀ x ∈ S.initial, 0 ≤ S.speedValue x)
    (he : ∀ p ∈ Z.evaluations, Z.spatial φ p ≤ -ε)
    (hb : ∀ p ∈ Z.evaluations, Z.majorant φ p ≤ C)
    (E : ℝ) (hC : C ≤ E) (hH : Z.H ≤ E) (hD : n*C ≤ E) :
    S.InverseData ε E ∧ S.RadialData E (Z.l/2) Z.L ∧ ∀ x, F (S.κ x) ≤ C := by
  have hb' (x : M) (i : Fin n) :
      ((|S.g x| ≤ C ∧ (-S.g x)⁻¹ ≤ C) ∧ ((S.datum x).linearPart i ≤ C ∧
        (S.datum x).constantPart i ≤ C) ∧
        |D ((S.chart x).e i) (S.radial x).theta (S.chart x).z * (S.datum x).drift i| ≤ C) := by
    rw [h.value,h.linear,h.constant,h.drift]
    simpa only [Zone.majorant,max_le_iff] using hb _ (h.evaluation h₀ x i)
  have hn : 0 < n := by exact_mod_cast h₁.dimension_pos
  let i₀ : Fin n := ⟨0,hn⟩
  refine ⟨⟨h.outer,fun x => (hb' x i₀).1.1.trans hC,fun x i => (hb' x i).2.1.1.trans hC,
    fun x i => (hb' x i).2.1.2.trans hC,?_⟩,⟨?_,fun x => (h.theta_mem x).2,?_,?_⟩,
    fun x => (h.speed_bound T h₁ hp h₀ hv x).trans (hb' x i₀).1.2⟩
  · intro x i
    rw [h.spatial]; exact he _ (h.evaluation h₀ x i)
  · intro x; linarith [(h.theta_mem x).1]
  · intro x
    rw [h.normal,abs_neg,abs_of_pos (h.orientation x)]
    exact (h.support_le x).trans hH
  intro x
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun i _ => (hb' x i).2.2)).trans ?_)
  simpa using hD

end Curved
end Slab

end ParabolicCurvature.Evolution
