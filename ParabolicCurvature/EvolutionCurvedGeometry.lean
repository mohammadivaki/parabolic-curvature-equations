import ParabolicCurvature.Gradient
import ParabolicCurvature.EvolutionRound
import ParabolicCurvature.SphericalData

/-! # The Riemannian spaceforms of nonzero curvature

In the two hyperquadric models the pole is the last coordinate vector.
The radial field is ϑ′ X − pole. Its squared length is the sum of the
squared support and the squared length of its tangential projection.
We use this identity to prove the support bounds of Lemma 5.1. -/
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Evolution

open RoundSphere

variable {n : ℕ} {a b C ε : ℝ} {F : (Fin n → ℝ) → ℝ}

def axial (v : Ambient (n+1)) := ⟪(pole n).val,v⟫

def quad (K : ℝ) (v w : Ambient (n+1)) :=
  ⟪v,w⟫ + (K-1) * axial v * axial w

theorem quad_pole (K : ℝ) (v : Ambient (n+1)) :
    quad K (pole n).val v = K * axial v := by
  simp [quad,axial]; ring

/-- In a strict annulus, ϑ varies between m and H and ϑ′ between l and L. -/
structure Zone (n : ℕ) where
  K : ℝ
  sign : K = 1 ∨ K = -1
  region : Set (Ambient (n+1))
  compact : IsCompact region
  m : ℝ
  H : ℝ
  l : ℝ
  L : ℝ
  positive : 0 < m
  outer : 0 < H
  north : 0 < l
  top : 0 < L
  base : ∀ x ∈ region, quad K x x = K
  height : ∀ x ∈ region, axial x ∈ Icc l L
  radial : ∀ x ∈ region, K * (1 - axial x ^ 2) ∈ Icc (m^2) (H^2)

namespace Zone
variable (Z : Zone n)
theorem sq : Z.K * Z.K = 1 := by rcases Z.sign with h|h <;> rw [h] <;> norm_num
theorem ne : Z.K ≠ 0 := by rcases Z.sign with h|h <;> rw [h] <;> norm_num
theorem abs : |Z.K| = 1 := by rcases Z.sign with h|h <;> rw [h] <;> norm_num
end Zone

variable {M U : Type} [TopologicalSpace M] [NormedAddCommGroup U]
    [NormedSpace ℝ U] {φ : SphericalDatum n}

namespace Slab

def support (S : Slab M U (Ambient (n+1)) F) (x : M) :=
  (S.radial x).s (S.chart x).z

/-- Position in the annulus, choice of outward normal, and the prescribed
function ϕ with its degree zero extensions in position and normal. -/
structure Curved (S : Slab M U (Ambient (n+1)) F) (Z : Zone n)
    (φ : SphericalDatum n) : Prop where
  K : ∀ x, (S.chart x).K = Z.K
  riemannian : ∀ x, (S.chart x).σ = 1
  metric : ∀ x v w, (S.chart x).B v w = quad Z.K v w
  north : ∀ x, (S.radial x).pole = (pole n).val
  origin : ∀ x, (S.radial x).b = -(S.radial x).pole
  position : ∀ x, (S.chart x).X (S.chart x).z ∈ Z.region
  orientation : ∀ x, 0 < S.support x
  continuous : Continuous S.support
  compatible : ∀ x ∉ S.initial, (S.chart x).InPast fun y =>
    (S.radial x).s y = S.support (S.patch x y)
  formula : ∀ x, (S.datum x).φ = φ
  outer : ∀ x, (S.speed x).Φ = fun y => -y⁻¹

namespace Curved
variable {S : Slab M U (Ambient (n+1)) F} {Z : Zone n}
variable (h : S.Curved Z φ)
include h

theorem ne (x : M) : (S.chart x).K ≠ 0 := by rw [h.K]; exact Z.ne

theorem μ (x : M) : (S.radial x).μ = Z.K := by
  simpa only [h.riemannian,mul_one,h.K] using (S.radial x).sign (h.ne x)

theorem theta_eq (x : M) :
    S.theta x = axial ((S.chart x).X (S.chart x).z) := by
  rw [theta,Chart.Radial.theta,ite_eq_right (h.ne x),h.μ,(S.frame x).sym,h.north,h.metric,
    quad_pole,← mul_assoc,Z.sq,one_mul]

theorem theta_mem (x : M) : S.theta x ∈ Icc Z.l Z.L := by
  rw [h.theta_eq]; exact Z.height _ (h.position x)

theorem normal (x : M) :
    (S.chart x).B ((S.chart x).N (S.chart x).z) (S.radial x).pole = -S.support x := by
  have hh := ((S.frame x).radial (h.ne x)).self_of_nhds
  rw [support,Chart.Radial.s,h.riemannian,one_mul,Chart.Radial.W,h.origin,map_add,map_neg,
    map_smul,app_add,app_smul,hh,mul_zero,add_zero,(S.frame x).sym]
  simp

theorem tangent (x : M) (i : Fin n) :
    (S.chart x).B ((S.chart x).E i) (S.radial x).pole = -(S.radial x).rho i := by
  have hh : (S.chart x).B ((S.chart x).X (S.chart x).z) ((S.chart x).E i) = 0 :=
    ((S.frame x).sym _ _).trans (((S.frame x).radialE (h.ne x) i).self_of_nhds)
  rw [Chart.Radial.rho,h.riemannian,one_mul,Chart.Radial.W,h.origin,map_add,map_neg,
    map_smul,app_add,app_smul,hh,mul_zero,add_zero,(S.frame x).sym]
  simp

theorem tangent_derivative (x : M) (i : Fin n) :
    D ((S.chart x).e i) (S.radial x).theta (S.chart x).z =
      Z.K * -(S.radial x).rho i := by
  let c := S.chart x
  let r := S.radial x
  have hd : DifferentiableAt ℝ (fun y => c.B (c.X y) r.pole) c.z :=
    (c.B.differentiableAt.comp c.z (diff (S.frame x).Xreg)).clm_apply (differentiableAt_const _)
  unfold Chart.Radial.theta
  simp only [ite_eq_right (h.ne x)]
  rw [D_mul _ (differentiableAt_const _) hd,D_const,zero_mul,add_zero,
    D_pair _ _ (diff (S.frame x).Xreg) (differentiableAt_const _),D_const,map_zero,zero_add,h.μ]
  exact congrArg (Z.K * ·) (h.tangent x i)

theorem components (x : M) :
    ∑ i, (S.radial x).rho i ^ 2 + S.support x ^ 2 = Z.K * (1 - S.theta x ^ 2) := by
  let c := S.chart x
  let r := S.radial x
  have hf : c.Frame := S.frame x
  have hv := congrArg (c.B r.pole) (hf.expand r.pole)
  have he (v) : c.B r.pole v = c.B v r.pole := (S.frame x).sym _ _
  have hx : c.B (c.X c.z) r.pole = Z.K * S.theta x := by
    rw [h.theta_eq,← he]
    simp only [c,r,h.north,h.metric,quad_pole]
  have hp : c.B r.pole r.pole = Z.K := by
    simp [c,r,h.north,h.metric,quad_pole,axial]
  have ht (i) : c.B (c.E i) r.pole = -r.rho i := h.tangent x i
  have hn : c.B (c.N c.z) r.pole = -S.support x := h.normal x
  have hk : c.K = Z.K := h.K x
  have hσ : c.σ = 1 := h.riemannian x
  simp only [map_add,map_sum,map_smul,smul_eq_mul] at hv
  simp only [hp,he,hx,ht,hn,hσ,hk,← mul_assoc,
    Z.sq,one_mul,neg_sq,← sq] at hv
  change (∑ i, r.rho i ^ 2) + S.support x ^ 2 = _
  linarith only [hv]


theorem projection (x : M) : (∑ i, (S.radial x).rho i ^ 2) + S.support x ^ 2 ∈
    Icc (Z.m^2) (Z.H^2) := by
  rw [h.components,h.theta_eq]; exact Z.radial _ (h.position x)

theorem support_le (x : M) : S.support x ≤ Z.H := by
  apply (sq_le_sq₀ (h.orientation x).le Z.outer.le).mp
  exact (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
    (h.projection x).2

theorem rho_le (x : M) (i : Fin n) : |(S.radial x).rho i| ≤ Z.H := by
  rw [← sq_le_sq₀ (abs_nonneg _) Z.outer.le,sq_abs]
  exact ((Finset.single_le_sum (f:=fun i => (S.radial x).rho i ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right (sq_nonneg _))).trans (h.projection x).2

theorem minimum {x : M} (hx : x ∉ S.initial) (hm : ∀ y, S.support x ≤ S.support y)
    (i : Fin n) : (S.radial x).rho i = 0 := by
  let c := S.chart x
  let r := S.radial x
  have ht : IsLocalMin (fun t : ℝ => r.s (c.z + t • c.e i)) 0 := by
    change ∀ᶠ t : ℝ in 𝓝 0, r.s (c.z + (0:ℝ) • c.e i) ≤ r.s (c.z + t • c.e i)
    simp only [zero_smul,add_zero]
    filter_upwards [(h.compatible x hx).2 i] with t he
    exact (hm _).trans_eq he.symm
  have hu := ((hasDerivAt_id' (0:ℝ)).smul_const (c.e i)).const_add c.z
  simp only [one_smul] at hu
  have hd := (diff (r.s_reg (S.frame x))).hasFDerivAt.comp_hasDerivAt_of_eq 0 hu
    (by simp [c])
  have he : c.κ i * r.rho i = 0 :=
    (r.support_first (S.frame x) i).symm.trans (ht.hasDerivAt_eq_zero hd)
  exact (mul_eq_zero.mp he).resolve_left (S.convex x i).ne'

/-- Lemma 5.1(i) on the strictly convex part of the flow.
In these coordinates ϑ² = K (1 - (ϑ′)²). -/
theorem first_order [CompactSpace M] (h₀ : ∀ x ∈ S.initial, S.support x = Z.m)
    (y : M) :
    let w := Real.sqrt (Z.K * (1 - S.theta y ^ 2))
    w / S.support y + (w / S.support y)⁻¹ ≤ 2*(Z.H/Z.m) ∧ S.support y ∈ Icc Z.m Z.H := by
  let w := fun x => Real.sqrt (Z.K * (1 - S.theta x ^ 2))
  have hw (x) : w x ∈ Icc Z.m Z.H := by
    have H := h.projection x
    rw [h.components] at H
    exact ⟨Real.le_sqrt_of_sq_le H.1,Real.sqrt_le_iff.mpr ⟨Z.outer.le,H.2⟩⟩
  refine lemma_5_1_i_strict Z.positive hw h.orientation h.continuous ?_
    (fun x _ => h.support_le x) y
  intro x hh
  by_cases hx : x ∈ S.initial
  · exact (h₀ x hx).ge
  rw [← sq_le_sq₀ Z.positive.le (h.orientation x).le]
  simpa only [h.minimum hx hh,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,Finset.sum_const_zero,zero_add] using (h.projection x).1


theorem lemma_5_1 [CompactSpace M] (h₀ : ∀ x ∈ S.initial, S.support x = Z.m)
    (y : M) : S.support y ∈ Icc Z.m Z.H :=
  (h.first_order h₀ y).2

end Curved
end Slab
end ParabolicCurvature.Evolution
