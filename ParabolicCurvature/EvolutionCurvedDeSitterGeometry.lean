import ParabolicCurvature.Gradient
import ParabolicCurvature.EvolutionCurvedHyperboloid

/-! # The de Sitter geometry of Lemma 5.1

The principal directions are spacelike, and the normal is future
timelike. The last coordinate of the normal is the support. Its
spatial maximum gives the compact hyperbolic Gauss image. -/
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

structure DeSitter (S : Slab M U (Ambient (n+1)) F) (a b : ℝ) : Prop where
  K : ∀ x, (S.chart x).K = 1
  lorentzian : ∀ x, (S.chart x).σ = -1
  metric : ∀ x v w, (S.chart x).B v w = quad (-1) v w
  north : ∀ x, (S.radial x).pole = (pole n).val
  origin : ∀ x, (S.radial x).b = (S.radial x).pole
  base : ∀ x, quad (-1) ((S.chart x).X (S.chart x).z) ((S.chart x).X (S.chart x).z) = 1
  position : ∀ x, axial ((S.chart x).X (S.chart x).z) ∈ Icc (sinh a) (sinh b)
  orientation : ∀ x, 0 < S.support x
  continuous : Continuous S.support
  compatible : ∀ x ∉ S.initial, (S.chart x).InPast fun y =>
    (S.radial x).s y = S.support (S.patch x y)

namespace DeSitter

variable (h : S.DeSitter a b)
include h

theorem μ (x : M) : (S.radial x).μ = -1 := by
  have he := (S.radial x).sign (by rw [h.K]; norm_num)
  rw [h.K,h.lorentzian] at he
  linarith

theorem theta_eq (x : M) :
    S.theta x = axial ((S.chart x).X (S.chart x).z) := by
  rw [theta,Chart.Radial.theta,h.K,ite_eq_right one_ne_zero,h.μ,
    (S.frame x).sym,h.north,h.metric,quad_pole,neg_one_mul,neg_one_mul,neg_neg]

theorem theta_mem (x : M) : S.theta x ∈ Icc (sinh a) (sinh b) := by
  rw [h.theta_eq]; exact h.position x

theorem normal (x : M) :
    (S.chart x).B ((S.chart x).N (S.chart x).z) (S.radial x).pole = -S.support x := by
  have hh := ((S.frame x).radial (by rw [h.K]; norm_num)).self_of_nhds
  rw [support,Chart.Radial.s,h.lorentzian,neg_one_mul,Chart.Radial.W,h.origin,map_add,
    map_smul,app_add,app_smul,hh,mul_zero,add_zero,(S.frame x).sym]
  simp

theorem tangent (x : M) (i : Fin n) :
    (S.chart x).B ((S.chart x).E i) (S.radial x).pole = -(S.radial x).rho i := by
  have hh : (S.chart x).B ((S.chart x).X (S.chart x).z) ((S.chart x).E i) = 0 :=
    ((S.frame x).sym _ _).trans (((S.frame x).radialE (by rw [h.K]; norm_num) i).self_of_nhds)
  rw [Chart.Radial.rho,h.lorentzian,neg_one_mul,Chart.Radial.W,h.origin,map_add,
    map_smul,app_add,app_smul,hh,mul_zero,add_zero,(S.frame x).sym]
  simp

theorem tangent_unit (x : M) (i : Fin n) : quad (-1) ((S.chart x).E i) ((S.chart x).E i) = 1 := by
  rw [← h.metric x,(S.frame x).basis]; simp [Chart.δ]

theorem normal_unit (x : M) :
    quad (-1) ((S.chart x).N (S.chart x).z) ((S.chart x).N (S.chart x).z) = -1 := by
  rw [← h.metric x,(S.frame x).unit.self_of_nhds,h.lorentzian]

theorem support_eq (x : M) : S.support x = axial ((S.chart x).N (S.chart x).z) := by
  have he := h.normal x
  rw [(S.frame x).sym,h.north,h.metric,quad_pole,neg_one_mul] at he
  exact (neg_injective he).symm

theorem rho_eq (x : M) (i : Fin n) : axial ((S.chart x).E i) = (S.radial x).rho i := by
  have he := h.tangent x i
  rw [(S.frame x).sym,h.north,h.metric,quad_pole,neg_one_mul] at he
  exact neg_injective he

theorem support_slice {x : M} {r : ℝ} {u : Directions n}
    (_hx : (S.chart x).X (S.chart x).z = HyperbolicMotion.normal r u.val)
    (hn : (S.chart x).N (S.chart x).z = HyperbolicMotion.point r u.val) :
    S.support x = cosh r := by
  rw [h.support_eq,hn,HyperbolicMotion.point_axial]

theorem tangent_derivative (x : M) (i : Fin n) :
    D ((S.chart x).e i) (S.radial x).theta (S.chart x).z =
      (-1:ℝ) * -(S.radial x).rho i := by
  let c := S.chart x
  let r := S.radial x
  have hd : DifferentiableAt ℝ (fun y => c.B (c.X y) r.pole) c.z :=
    (c.B.differentiableAt.comp c.z (diff (S.frame x).Xreg)).clm_apply (differentiableAt_const _)
  unfold Chart.Radial.theta
  simp only [h.K,ite_eq_right one_ne_zero]
  rw [D_mul _ (differentiableAt_const _) hd,D_const,zero_mul,add_zero,
    D_pair _ _ (diff (S.frame x).Xreg) (differentiableAt_const _),D_const,map_zero,zero_add,h.μ]
  exact congrArg ((-1:ℝ) * ·) (h.tangent x i)

theorem components (x : M) :
    S.support x ^ 2 = 1 + S.theta x ^ 2 + ∑ i, (S.radial x).rho i ^ 2 := by
  let c := S.chart x
  let r := S.radial x
  have hf : c.Frame := S.frame x
  have hv := congrArg (c.B r.pole) (hf.expand r.pole)
  have he (v) : c.B r.pole v = c.B v r.pole := (S.frame x).sym _ _
  have hx : c.B (c.X c.z) r.pole = (-1:ℝ) * S.theta x := by
    rw [h.theta_eq,← he]
    simp only [c,r,h.north,h.metric,quad_pole]
  have hp : c.B r.pole r.pole = (-1:ℝ) := by
    simp [c,r,h.north,h.metric,quad_pole,axial]
  have ht (i) : c.B (c.E i) r.pole = -r.rho i := h.tangent x i
  have hn : c.B (c.N c.z) r.pole = -S.support x := h.normal x
  have hk : c.K = 1 := h.K x
  have hσ : c.σ = -1 := h.lorentzian x
  simp only [map_add,map_sum,map_smul,smul_eq_mul] at hv
  simp only [hp,he,hx,ht,hn,hσ,hk,one_mul,neg_one_mul,neg_neg,neg_sq,← sq] at hv
  change S.support x ^ 2 = 1 + S.theta x ^ 2 + ∑ i, r.rho i ^ 2
  linarith only [hv]



theorem support_ge (x : M) : 1 ≤ S.support x := by
  have hh : 0 ≤ ∑ i, (S.radial x).rho i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← sq_le_sq₀ zero_le_one (h.orientation x).le,h.components]
  linarith [sq_nonneg (S.theta x)]

theorem rho_le (x : M) (i : Fin n) : |(S.radial x).rho i| ≤ S.support x := by
  rw [← sq_le_sq₀ (abs_nonneg _) (h.orientation x).le,sq_abs,h.components]
  exact (Finset.single_le_sum (f:=fun i => (S.radial x).rho i ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (by positivity))

theorem maximum {x : M} (hx : x ∉ S.initial) (hm : ∀ y, S.support y ≤ S.support x)
    (i : Fin n) : (S.radial x).rho i = 0 := by
  let c := S.chart x
  let r := S.radial x
  have ht : IsLocalMax (fun t : ℝ => r.s (c.z + t • c.e i)) 0 := by
    change ∀ᶠ t : ℝ in 𝓝 0, r.s (c.z + t • c.e i) ≤ r.s (c.z + (0:ℝ) • c.e i)
    simp only [zero_smul,add_zero]
    filter_upwards [(h.compatible x hx).2 i] with t he
    exact he.trans_le (hm _)
  have hu := ((hasDerivAt_id' (0:ℝ)).smul_const (c.e i)).const_add c.z
  simp only [one_smul] at hu
  have hd := (diff (r.s_reg (S.frame x))).hasFDerivAt.comp_hasDerivAt_of_eq 0 hu
    (by simp [c])
  have he : c.κ i * r.rho i = 0 :=
    (r.support_first (S.frame x) i).symm.trans (ht.hasDerivAt_eq_zero hd)
  exact (mul_eq_zero.mp he).resolve_left (S.convex x i).ne'


/-- For σ = -1 the upper estimate is the bound on 1/v.
The warping function is ϑ = √(1 + (ϑ′)²). -/
theorem first_order [CompactSpace M] (ha : 0 < a)
    (h₀ : ∀ x ∈ S.initial, S.support x ≤ cosh b) (y : M) :
    let w := Real.sqrt (1 + S.theta y ^ 2)
    w / S.support y + (w / S.support y)⁻¹ ≤ 2*(cosh b / 1) ∧
      S.support y ∈ Icc 1 (cosh b) := by
  let w := fun x => Real.sqrt (1 + S.theta x ^ 2)
  have hw (x) : w x ∈ Icc 1 (cosh b) := by
    have ht := h.theta_mem x
    refine ⟨Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (S.theta x)]),
      Real.sqrt_le_iff.mpr ⟨(cosh_pos b).le,?_⟩⟩
    linarith only [cosh_sq_sub_sinh_sq b,pow_le_pow_left₀
      ((sinh_pos_iff.mpr ha).le.trans ht.1) ht.2 2]
  refine lemma_5_1_i_strict one_pos hw h.orientation h.continuous
    (fun x _ => h.support_ge x) ?_ y
  intro x hh
  by_cases hx : x ∈ S.initial
  · exact h₀ x hx
  rw [← sq_le_sq₀ (h.orientation x).le (cosh_pos b).le,h.components]
  simp only [h.maximum hx hh,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,Finset.sum_const_zero,add_zero]
  have ht := h.theta_mem x
  linarith only [cosh_sq_sub_sinh_sq b,pow_le_pow_left₀
    ((sinh_pos_iff.mpr ha).le.trans ht.1) ht.2 2]

theorem support_le [CompactSpace M] (ha : 0 < a)
    (h₀ : ∀ x ∈ S.initial, S.support x ≤ cosh b) (y : M) : S.support y ≤ cosh b :=
  (h.first_order ha h₀ y).2.2

end DeSitter
end Slab

end ParabolicCurvature.Evolution
