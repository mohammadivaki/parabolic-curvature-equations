import ParabolicCurvature.EvolutionTrace
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Positivity

/-! # The inverse-curvature quadratic form and the trace inequality -/
noncomputable section
open Filter Topology
open scoped ContDiff

namespace ParabolicCurvature.Evolution

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {c : Chart n U V} {r : c.Radial} {b : MatrixField U n} {d : Datum r} {f : Curvature c}

def secondF (f : Curvature c) (i : Fin n) :=
  fderiv ℝ (fderiv ℝ f.F) (field c.A c.z)
    (D (c.e i) (field c.A) c.z) (D (c.e i) (field c.A) c.z)

/-- Inequality (5.1) along the spatial derivatives of the shape operator. -/
def InverseQuadratic (f : Curvature c) :=
  ∀ i, 2 / f.value c.z * D (c.e i) f.value c.z ^ 2 ≤ secondF f i + 2 * inverseTerm f i i

theorem good_identity (f : Curvature c) (i : Fin n) :
    goodTerm f i = f.prime * (secondF f i + 2 * inverseTerm f i i) +
      f.second * D (c.e i) f.value c.z ^ 2 := by
  unfold goodTerm Curvature.quadratic secondF
  ring

theorem good_nonneg (hi : InverseQuadratic f) (hp : 0 ≤ f.prime)
    (hq : 0 ≤ f.second + f.prime * (2 / f.value c.z)) (i : Fin n) :
    0 ≤ goodTerm f i := by
  rw [good_identity]
  linarith only [mul_le_mul_of_nonneg_left (hi i) hp,
    mul_nonneg hq (sq_nonneg (D (c.e i) f.value c.z))]

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
theorem outer_identity (h : f.Φ = id) :
    f.speed c.z = f.value c.z ∧ f.prime = 1 ∧ f.second = 0 := by
  have he : fderiv ℝ (id : ℝ → ℝ) = fun _ => ContinuousLinearMap.id ℝ ℝ := by
    funext x; simp
  simp [Curvature.speed,h,Curvature.prime,Curvature.second,D,he]

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
theorem outer_inverse (h : f.Φ = fun x => -x⁻¹) (hp : 0 < f.value c.z) :
    f.speed c.z = -(f.value c.z)⁻¹ ∧ f.prime = (f.value c.z)⁻¹ ^ 2 ∧
    f.second = -(f.value c.z)⁻¹ ^ 2 * (2 / f.value c.z) := by
  have he (x : ℝ) (hx : x ≠ 0) : D (1:ℝ) f.Φ x = x⁻¹^2 := by
    have hh := ((hasDerivAt_id' x).inv hx).neg
    rw [h,D]
    change deriv (fun y : ℝ => -y⁻¹) x = _
    erw [hh.deriv]
    field_simp
  refine ⟨by simp [Curvature.speed,h],he _ hp.ne',?_⟩
  have hd : D (1:ℝ) f.Φ =ᶠ[𝓝 (f.value c.z)] fun x => x⁻¹^2 :=
    (eventually_ne_nhds hp.ne').mono he
  have hc : ContDiffAt ℝ 2 f.Φ (f.value c.z) := f.outer.of_le (by simp)
  rw [Curvature.second,← DD hc,D_congr _ hd]
  have hh := ((hasDerivAt_id' (f.value c.z)).inv hp.ne').pow 2
  change deriv (fun x : ℝ => x⁻¹^2) (f.value c.z) = _
  erw [hh.deriv]
  norm_num [Pi.inv_apply]
  field_simp

theorem trace_pos (hb : Inverse c b) (h : c.Frame) (hk : ∀ i, 0 < c.κ i) (hn : 0 < n) :
    0 < traceB b c.z := by
  rw [hb.trace_eq h]
  exact Finset.sum_pos (fun i _ => inv_pos.mpr (hk i))
    ⟨⟨0,hn⟩,Finset.mem_univ _⟩

theorem trace_component_le (hb : Inverse c b) (h : c.Frame) (hk : ∀ i, 0 < c.κ i) (i : Fin n) :
    (c.κ i)⁻¹ ≤ traceB b c.z := by
  rw [hb.trace_eq h]
  exact Finset.single_le_sum (f:=fun i => (c.κ i)⁻¹)
    (fun j _ => (inv_pos.mpr (hk j)).le) (Finset.mem_univ i)

/-- The Cauchy–Schwarz inequality for the principal radii. -/
theorem trace_square (hb : Inverse c b) (h : c.Frame) (hn : 0 < n) :
    (traceB b c.z)^2 / n ≤ ∑ i, (c.κ i)⁻¹^2 := by
  rw [hb.trace_eq h,div_le_iff₀ (by exact_mod_cast hn)]
  simpa [mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => (c.κ i)⁻¹) (fun _ => (1:ℝ))

theorem trace_inequality {a C M : ℝ} (h : c.Motion (velocity d f)) (hb : Inverse c b)
    (hk : ∀ i, 0 < c.κ i) (hn : 0 < n) (ha : 0 ≤ a)
    (hgood : ∀ i, 0 ≤ goodTerm f i)
    (hxx : ∀ i, c.K * (velocity d f c.z - f.prime * f.value c.z) + d.xx i ≤ -a)
    (hl : ∀ i, d.linearPart i ≤ M) (hc : ∀ i, d.constantPart i ≤ C) :
    driftL d f (traceB b) ≤
      (-c.σ * f.prime * f.square + c.K * f.prime * f.tr) * traceB b c.z +
      n * (c.σ * (f.prime * f.value c.z + velocity d f c.z)) +
      (-a * ((traceB b c.z)^2 / n) + M * traceB b c.z + n * C) := by
  rw [trace_evolution h hb]
  apply add_le_add_right
  have he (i) : traceTerm d f i ≤ -a * ((c.κ i)⁻¹^2) + M * (c.κ i)⁻¹ + C := by
    rw [traceTerm,mul_comm (-a),mul_comm M]
    refine add_le_add (add_le_add ?_ ?_) (hc i)
    · exact mul_le_mul_of_nonneg_left ((sub_le_self _ (hgood i)).trans (hxx i)) (sq_nonneg _)
    · exact mul_le_mul_of_nonneg_left (hl i) (inv_pos.mpr (hk i)).le
  refine (Finset.sum_le_sum (s:=Finset.univ) fun i _ => he i).trans ?_
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← hb.trace_eq h.toFrame]
  exact add_le_add_left (add_le_add_left (mul_le_mul_of_nonpos_left
    (trace_square hb h.toFrame hn) (neg_nonpos.mpr ha)) _) _

end ParabolicCurvature.Evolution
