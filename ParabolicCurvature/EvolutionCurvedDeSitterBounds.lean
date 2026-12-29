import ParabolicCurvature.EvolutionCurvedDeSitterData

/-! # The estimates for the reciprocal speed in de Sitter space -/
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Evolution

open RoundSphere

variable {n : ℕ} {a b C ε : ℝ} {F : (Fin n → ℝ) → ℝ}

open Real

variable {M U : Type} [TopologicalSpace M] [NormedAddCommGroup U]
    [NormedSpace ℝ U] {φ : SphericalDatum n}

namespace Slab

variable {S : Slab M U (Ambient (n+1)) F}

structure DeSitterReciprocal (S : Slab M U (Ambient (n+1)) F) (a b : ℝ)
    (φ : DeSitterDatum n) : Prop extends S.DeSitter a b where
  formula : ∀ x, (S.datum x).φ = φ
  outer : ∀ x, (S.speed x).Φ = fun y => -y⁻¹

def StartsOuter (S : Slab M U (Ambient (n+1)) F) (b : ℝ) : Prop :=
  ∀ x ∈ S.initial, (∃ u : Directions n,
    (S.chart x).X (S.chart x).z = HyperbolicMotion.normal b u.val ∧
    (S.chart x).N (S.chart x).z = HyperbolicMotion.point b u.val) ∧
    ∀ i, S.κ x i = tanh b

namespace DeSitterReciprocal

variable (h : S.DeSitterReciprocal a b φ)
include h

theorem arguments [CompactSpace M] (ha : 0 < a) (h₀ : ∀ x ∈ S.initial, S.support x ≤ cosh b)
    (x : M) : args (S.radial x) (S.chart x).z ∈ DeSitterMotion.arguments n a b := by
  have hh : S.support x ∈ Icc 1 (cosh b) := ⟨h.support_ge x,h.support_le ha h₀ x⟩
  refine ⟨hh,⟨h.base x,h.position x⟩,h.normal_unit x,?_⟩
  change axial ((S.chart x).N (S.chart x).z) ∈ Icc (cosh 0) (cosh b)
  rw [← h.support_eq,cosh_zero]
  exact hh

theorem evaluation [CompactSpace M] (ha : 0 < a) (h₀ : ∀ x ∈ S.initial, S.support x ≤ cosh b)
    (x : M) (i : Fin n) : (args (S.radial x) (S.chart x).z,(S.chart x).E i) ∈
      DeSitterMotion.evaluations n a b := by
  refine ⟨h.arguments ha h₀ x,⟨h.tangent_unit x i,?_⟩,?_⟩
  · rw [h.rho_eq]
    exact (h.rho_le x i).trans (h.support_le ha h₀ x)
  rw [← h.metric x]
  exact ((S.frame x).radialE (by rw [h.K]; norm_num) i).self_of_nhds

theorem value (x : M) : S.g x = φ (args (S.radial x) (S.chart x).z) := by
  rw [g,Datum.value,Function.comp_apply,h.formula]

theorem spatial (x : M) (i : Fin n) :
    (S.chart x).K * S.g x + (S.datum x).xx i =
      DeSitterMotion.spatial φ (args (S.radial x) (S.chart x).z,(S.chart x).E i) := by
  rw [h.K,one_mul,h.value,Datum.xx,Datum.H,h.formula]
  rfl

theorem linear (x : M) (i : Fin n) :
    (S.datum x).linearPart i =
      DeSitterMotion.linear φ (args (S.radial x) (S.chart x).z,(S.chart x).E i) := by
  rw [Datum.linearPart,h.lorentzian,h.K,one_mul,
    show (S.radial x).theta (S.chart x).z = _ from h.theta_eq x]
  simp only [DeSitterMotion.linear,args,DeSitterMotion.rho,h.rho_eq,Datum.ds,D,Datum.dx,Datum.dn,Datum.H,h.formula]
  rfl

theorem constant (x : M) (i : Fin n) :
    (S.datum x).constantPart i =
      DeSitterMotion.constant φ (args (S.radial x) (S.chart x).z,(S.chart x).E i) := by
  rw [Datum.constantPart,h.lorentzian]
  simp only [DeSitterMotion.constant,args,DeSitterMotion.rho,h.rho_eq,Datum.ds,D,Datum.yy,Datum.H,h.formula]
  rfl

theorem drift (x : M) (i : Fin n) :
    D ((S.chart x).e i) (S.radial x).theta (S.chart x).z * (S.datum x).drift i =
      DeSitterMotion.drift φ (args (S.radial x) (S.chart x).z,(S.chart x).E i) := by
  rw [h.tangent_derivative]
  simp only [DeSitterMotion.drift,DeSitterMotion.rho,h.rho_eq,Datum.drift,Datum.ds,D,Datum.dn,h.formula]
  rfl

variable [CompactSpace M]

theorem speed_bound (T : Timed S) (h₁ : Assumption31i F) (hp : DeSitterMotion.Data a b φ)
    (ha : 0 < a) (h₀ : ∀ x ∈ S.initial, S.support x ≤ cosh b)
    (hv : ∀ x ∈ S.initial, 0 ≤ S.speedValue x) (x : M) :
    F (S.κ x) ≤ (-S.g x)⁻¹ := by
  have he (y : M) : 0 ≤ (S.speed y).prime := by
    have hu : 0 < (S.speed y).value (S.chart y).z :=
      (S.value y).symm ▸ h₁.positive _ (S.convex y)
    rw [(outer_inverse (h.outer y) hu).2.1]
    exact sq_nonneg _
  have hu := expanding T h₁ he hv x
  rw [speedValue,velocity,Curvature.speed,Function.comp_apply,h.outer,S.value] at hu
  have hh : S.g x < 0 := (h.value x).trans_lt (hp.negative _ (h.arguments ha h₀ x))
  rw [le_inv_comm₀ (h₁.positive (S.κ x) (S.convex x)) (neg_pos.mpr hh)]
  change 0 ≤ S.g x - -(F (S.κ x))⁻¹ at hu
  linarith

theorem estimates (T : Timed S) (h₁ : Assumption31i F) (hp : DeSitterMotion.Data a b φ)
    (ha : 0 < a) (h₀ : ∀ x ∈ S.initial, S.support x ≤ cosh b)
    (hv : ∀ x ∈ S.initial, 0 ≤ S.speedValue x)
    (he : ∀ p ∈ DeSitterMotion.evaluations n a b, DeSitterMotion.spatial φ p ≤ -ε)
    (hb : ∀ p ∈ DeSitterMotion.evaluations n a b, DeSitterMotion.majorant φ p ≤ C)
    (E : ℝ) (hC : C ≤ E) (hH : cosh b ≤ E) (hD : n*C ≤ E) :
    S.InverseData ε E ∧ S.RadialData E (sinh a/2) (sinh b) ∧ ∀ x, F (S.κ x) ≤ C := by
  have hb' (x : M) (i : Fin n) :
      ((|S.g x| ≤ C ∧ (-S.g x)⁻¹ ≤ C) ∧ ((S.datum x).linearPart i ≤ C ∧
        (S.datum x).constantPart i ≤ C) ∧
        |D ((S.chart x).e i) (S.radial x).theta (S.chart x).z * (S.datum x).drift i| ≤ C) := by
    rw [h.value,h.linear,h.constant,h.drift]
    simpa only [DeSitterMotion.majorant,max_le_iff] using hb _ (h.evaluation ha h₀ x i)
  have hn : 0 < n := by exact_mod_cast h₁.dimension_pos
  let i₀ : Fin n := ⟨0,hn⟩
  refine ⟨⟨h.outer,fun x => (hb' x i₀).1.1.trans hC,fun x i => (hb' x i).2.1.1.trans hC,
    fun x i => (hb' x i).2.1.2.trans hC,?_⟩,⟨?_,fun x => (h.theta_mem x).2,?_,?_⟩,
    fun x => (h.speed_bound T h₁ hp ha h₀ hv x).trans (hb' x i₀).1.2⟩
  · intro x i
    rw [h.spatial]; exact he _ (h.evaluation ha h₀ x i)
  · intro x; linarith [(h.theta_mem x).1]
  · intro x
    rw [h.normal,abs_neg,abs_of_pos (h.orientation x)]
    exact (h.support_le ha h₀ x).trans hH
  intro x
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun i _ => (hb' x i).2.2)).trans ?_)
  simpa using hD


end DeSitterReciprocal
end Slab

end ParabolicCurvature.Evolution
