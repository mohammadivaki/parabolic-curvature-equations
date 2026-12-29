import ParabolicCurvature.EvolutionPower

/-! # The Hessian on the dual space in Lemma 5.3 -/
noncomputable section
open Filter Topology
open scoped ContDiff

namespace ParabolicCurvature.Evolution

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {c : Chart n U V} {r : c.Radial} {b : MatrixField U n} {d : Datum r} {f : Curvature c}

namespace Power

variable {q : ℝ} {φ : V → ℝ} (h : Power d q φ)
include h

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
theorem degree_zero : ∀ᶠ t : ℝ in 𝓝 1, φ (t • c.N c.z) = φ (c.N c.z) := by
  filter_upwards [d.degreeN] with t ht
  simp only [h.formula,args] at ht
  exact mul_left_cancel₀ (Real.rpow_pos_of_pos h.support _).ne' ht

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
theorem radial_derivative :
    D (c.N c.z) (fun u => φ u ^ (1/q)) (c.N c.z) = 0 := by
  let g (u : V) := φ u ^ (1/q)
  have hg : ContDiffAt ℝ ∞ g (c.N c.z) :=
    (Real.contDiffAt_rpow_const_of_ne h.positive.ne').comp _ h.regular
  have hd := (hasDerivAt_id' (1:ℝ)).smul_const (c.N c.z)
  rw [one_smul] at hd
  have he : (g ∘ (fun t : ℝ => t • c.N c.z)) =ᶠ[𝓝 1] fun _ => g (c.N c.z) :=
    h.degree_zero.mono fun _ ht => congrArg (fun x : ℝ => x ^ (1/q)) ht
  have ht := (diff hg).hasFDerivAt.comp_hasDerivAt_of_eq 1 hd (one_smul _ _).symm
  exact ht.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)

/-- For a unit speed geodesic in the sphere or hyperboloid the ambient
acceleration is a multiple of the position vector. Thus the evaluation
on the tangent line used in the estimates is the intrinsic Hessian. -/
theorem geodesic_ratio (i : Fin n) (γ : ℝ → V) (k : ℝ) (hg : ContDiffAt ℝ ∞ γ 0)
    (h₀ : γ 0 = c.N c.z) (h₁ : D (1:ℝ) γ 0 = c.E i)
    (h₂ : D (1:ℝ) (D (1:ℝ) γ) 0 = k • c.N c.z) :
    ratio c q φ i = deriv (deriv (fun t => φ (γ t) ^ (1/q))) 0 / φ (c.N c.z) ^ (1/q) := by
  let g (u : V) := φ u ^ (1/q)
  have hreg : ContDiffAt ℝ ∞ g (c.N c.z) :=
    (Real.contDiffAt_rpow_const_of_ne h.positive.ne').comp _ h.regular
  have he := DD_comp (1:ℝ) (1:ℝ) (show ContDiffAt ℝ ∞ g (γ 0) by rw [h₀]; exact hreg) hg
  have hv : D (k • c.N c.z) g (c.N c.z) = 0 := by
    have hr : D (c.N c.z) g (c.N c.z) = 0 := h.radial_derivative
    unfold D at hr ⊢
    rw [map_smul,hr,smul_zero]
  rw [h₀,h₁,h₂,hv,zero_add] at he
  unfold ratio
  congr 1
  exact (second_line_zero _ hreg).trans he.symm

end Power

end ParabolicCurvature.Evolution
