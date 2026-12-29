import ParabolicCurvature.EvolutionDirectBound

/-! # The Euclidean power motion in an annulus -/
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Evolution

variable {n : ℕ} {a b C ε : ℝ} {P : PrescribedData n}

variable {M U : Type} [TopologicalSpace M] [NormedAddCommGroup U]
    [NormedSpace ℝ U] {F : (Fin n → ℝ) → ℝ}

open ChristoffelMinkowski
variable {ψ : Ambient n → ℝ} {q c : ℝ}

namespace Slab

variable {S : Slab M U (Ambient n) F}

structure Direct (S : Slab M U (Ambient n) F) (ψ : Ambient n → ℝ) (q : ℝ) (a b : ℝ) : Prop where
  flat : ∀ x, (S.chart x).K = 0
  riemannian : ∀ x, (S.chart x).σ = 1
  metric : ∀ x v w, (S.chart x).B v w = ⟪v,w⟫
  origin : ∀ x, (S.radial x).b = 0
  support : ∀ x, (S.radial x).s (S.chart x).z ∈ Icc a b
  position : ∀ x, ‖(S.chart x).X (S.chart x).z‖ ∈ Icc a b
  formula : ∀ x, (S.datum x).φ = powerDatum ψ q
  outer : ∀ x, (S.speed x).Φ = id
  expanding : ∀ x, F (S.κ x) ≤ S.g x

namespace Direct

variable (h : S.Direct ψ q a b)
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

theorem value (x : M) : S.g x = powerDatum ψ q (args (S.radial x) (S.chart x).z) := by
  rw [g,Datum.value,Function.comp_apply,h.formula]


theorem power (ha : 0 < a) (hψ : PositiveSmooth ψ) (x : M) :
    Power (S.datum x) q (angular ψ) := by
  let u : Directions n := ⟨_,(h.range x).2.2⟩
  have hh : 0 < angular ψ u.val := by rw [angular_val]; exact hψ.positive u
  exact ⟨fun p => congrFun (h.formula x) p,hh,ha.trans_le (h.support x).1,angular_smooth hψ u⟩

theorem ratio (hψ : PositiveSmooth ψ)
    (ht : ∀ u v : Directions n, ⟪u.val,v.val⟫ = 0 → ε ≤ normalTest ψ q c (u,v))
    (x : M) (i : Fin n) : ε ≤ c + Power.ratio (S.chart x) q (angular ψ) i := by
  let u : Directions n := ⟨(S.chart x).N (S.chart x).z, (h.range x).2.2⟩
  let v : Directions n := ⟨(S.chart x).E i,Metric.mem_sphere.mpr
    (by rw [dist_zero_right,h.unit_tangent])⟩
  have ho : ⟪u.val,v.val⟫ = 0 := by
    have hh := (S.frame x).perpE i
    rw [h.metric,real_inner_comm] at hh
    exact hh
  have he : deriv (deriv (fun t : ℝ => angular ψ (u.val + t • v.val) ^ (1/q))) 0 =
      fderiv ℝ (fderiv ℝ (normalPower ψ q)) u.val v.val v.val :=
    second_line_zero v.val (normalPower_smooth hψ q u)
  have he' : deriv (deriv (fun t : ℝ => angular ψ
      ((S.chart x).N (S.chart x).z + t • (S.chart x).E i) ^ (1/q))) 0 = _ := he
  rw [Power.ratio,he']
  exact ht u v ho

end Direct
theorem direct_uniform (ha : 0 < a) (b q : ℝ) (hψ : PositiveSmooth ψ) :
    ∃ ℓ L : ℝ, 0 < ℓ ∧ 0 < L ∧
      ∀ {W D : Type} [TopologicalSpace W] [NormedAddCommGroup D] [NormedSpace ℝ D]
      (T : Slab W D (Ambient n) F), T.Direct ψ q a b → T.FlatPower q (angular ψ) ℓ L := by
  obtain ⟨C,hC,hb⟩ := powerDatum_bounds (b:=b) hψ q ha
  let R := max 1 b
  let E := max (max C R) (4 * (C*R*R))
  have hD : 4 * (C*R*R) ≤ E := le_max_right _ _
  have hE : C ≤ E := le_max_of_le_left (le_max_left _ _)
  have hR : b ≤ E := le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
  refine ⟨C⁻¹,E,inv_pos.mpr hC,hC.trans_le hE,?_⟩
  intro W D _ _ _ T h
  have hh (x : W) (i : Fin n) : (T.datum x).linearPart i ≤ E ∧
      (T.datum x).constantPart i ≤ E := by
    have hs : |(T.radial x).s (T.chart x).z| ≤ R := by
      rw [abs_of_pos (ha.trans_le (h.support x).1)]
      exact le_max_of_le_right (h.support x).2
    have hx := (hb _ (h.range x)).2.2
    have he (d : Datum (T.radial x)) (hd : d.φ = powerDatum ψ q) :=
      data_bound (d:=d) (h.flat x) (h.riemannian x) (h.unit_normal x)
        i (h.unit_tangent x i) (le_max_left 1 b) hs
        (le_max_of_le_right (h.rho_le x i))
        (by rw [hd]; exact hx.1 : ‖fderiv ℝ d.φ (args (T.radial x) (T.chart x).z)‖ ≤ C)
        (by rw [Datum.H,hd]; exact hx.2)
    exact ⟨(he _ (h.formula x)).1.trans hD,(he _ (h.formula x)).2.trans hD⟩
  refine ⟨⟨h.outer,h.power ha hψ,?_,?_,?_,fun x i => (hh x i).2⟩,h.flat,h.riemannian,
    fun x => (h.support x).2.trans hR,h.expanding⟩
  · intro x
    rw [h.value]
    exact (inv_le_comm₀ hC (powerDatum_reg hψ q ha (h.range x)).1).mpr
      (hb _ (h.range x)).2.1
  · intro x
    rw [h.value]
    exact (le_abs_self _).trans ((hb _ (h.range x)).1.trans hE)
  intro x i
  simp only [(h.power ha hψ x).linear_eq,h.flat,h.riemannian,Chart.Radial.theta,
    ite_eq_left,one_mul,mul_one,zero_mul,sub_zero]
  rw [Datum.ds,Evolution.D,h.formula,← Real.norm_eq_abs]
  have ht := (fderiv ℝ (powerDatum ψ q) (args (T.radial x) (T.chart x).z)).le_of_opNorm_le
    (hb _ (h.range x)).2.2.1 (1,0,0)
  simpa [Prod.norm_def] using ht.trans (by simpa [Prod.norm_def] using hE : C *
    ‖((1,0,0) : Args (Ambient n))‖ ≤ E)

end Slab
end ParabolicCurvature.Evolution
