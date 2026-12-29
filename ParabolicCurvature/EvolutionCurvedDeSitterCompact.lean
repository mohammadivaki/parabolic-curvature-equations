import ParabolicCurvature.EvolutionCurvedDeSitterGeometry

/-! # The compact set of normal and tangent directions in de Sitter space -/
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Evolution

open RoundSphere

variable {n : ℕ} {a b C ε : ℝ} {F : (Fin n → ℝ) → ℝ}

namespace DeSitterMotion
open Real

def annulus (n : ℕ) (a b : ℝ) : Set (Ambient (n+1)) :=
  {x | quad (-1) x x = 1 ∧ axial x ∈ Icc (sinh a) (sinh b)}

def unit (n : ℕ) (b : ℝ) : Set (Ambient (n+1)) :=
  {v | quad (-1) v v = 1 ∧ |axial v| ≤ cosh b}

theorem compact_unit (n : ℕ) (b : ℝ) : IsCompact (unit n b) := by
  apply (isCompact_closedBall (0 : Ambient (n+1)) (1 + 2 * cosh b)).of_isClosed_subset
  · have hc : Continuous (fun v : Ambient (n+1) => quad (-1) v v) := by
      unfold quad axial; fun_prop
    have hu : Continuous (fun v : Ambient (n+1) => |axial v|) := by
      unfold axial; fun_prop
    exact (isClosed_eq hc continuous_const).inter (isClosed_le hu continuous_const)
  intro v hv
  rw [Metric.mem_closedBall,dist_zero_right,← sq_le_sq₀ (norm_nonneg _)
    (by linarith [cosh_pos b] : 0 ≤ 1 + 2 * cosh b)]
  have he := hv.1
  rw [quad,real_inner_self_eq_norm_sq] at he
  have hh : axial v ^ 2 ≤ cosh b ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hv.2 _
  nlinarith only [he,hh,cosh_pos b]

theorem compact_annulus (n : ℕ) (a b : ℝ) : IsCompact (annulus n a b) := by
  apply (compact_unit n (|a|+|b|)).of_isClosed_subset
  · have hc : Continuous (fun v : Ambient (n+1) => quad (-1) v v) := by
      unfold quad axial; fun_prop
    have hu : Continuous (fun v : Ambient (n+1) => axial v) := by
      unfold axial; fun_prop
    exact (isClosed_eq hc continuous_const).inter (isClosed_Icc.preimage hu)
  rintro v ⟨he,h₁,h₂⟩
  have hl := (sinh_le_sinh.mpr
    (by linarith [neg_le_abs a,abs_nonneg b] : -a ≤ |a|+|b|)).trans (sinh_lt_cosh _).le
  have hu := (sinh_le_sinh.mpr
    (by linarith [le_abs_self b,abs_nonneg a] : b ≤ |a|+|b|)).trans (sinh_lt_cosh _).le
  rw [sinh_neg] at hl
  exact ⟨he,abs_le.mpr ⟨by linarith,h₂.trans hu⟩⟩

def arguments (n : ℕ) (a b : ℝ) : Set (Args (Ambient (n+1))) :=
  Icc 1 (cosh b) ×ˢ (annulus n a b ×ˢ HyperbolicMotion.annulus n 0 b)

theorem compact_arguments (n : ℕ) (a b : ℝ) : IsCompact (arguments n a b) :=
  isCompact_Icc.prod ((compact_annulus n a b).prod (HyperbolicMotion.compact n 0 b))

abbrev Evaluation (n : ℕ) := Args (Ambient (n+1)) × Ambient (n+1)

def evaluations (n : ℕ) (a b : ℝ) : Set (Evaluation n) :=
  {p | p.1 ∈ arguments n a b ∧ p.2 ∈ unit n b ∧ quad (-1) p.2 p.1.2.1 = 0}

theorem compact_evaluations (n : ℕ) (a b : ℝ) : IsCompact (evaluations n a b) := by
  have hc : Continuous (fun p : Evaluation n => quad (-1) p.2 p.1.2.1) := by
    unfold quad axial; fun_prop
  have he : (evaluations n a b) = (arguments n a b ×ˢ unit n b) ∩
      {p : Evaluation n | quad (-1) p.2 p.1.2.1 = 0} := by
    ext p; simp [evaluations,and_assoc]
  rw [he]
  exact ((compact_arguments n a b).prod (compact_unit n b)).inter_right (isClosed_eq hc continuous_const)

def spatial (φ : SphericalDatum n) (p : Evaluation n) :=
  φ p.1 + fderiv ℝ (fderiv ℝ φ) p.1 (0,p.2,0) (0,p.2,0)

/-- The hypotheses on ϕ = −1/f on its degree zero extension. -/
structure Data (a b : ℝ) (φ : SphericalDatum n) : Prop where
  smooth : ∀ p ∈ arguments n a b, ContDiffAt ℝ ∞ φ p
  negative : ∀ p ∈ arguments n a b, φ p < 0
  hessian : ∀ p ∈ (evaluations n a b), spatial φ p < 0

def rho (v : Ambient (n+1)) := axial v

def linear (φ : SphericalDatum n) (p : Evaluation n) :=
  let D := fderiv ℝ φ p.1
  let H := fderiv ℝ (fderiv ℝ φ) p.1
  let x := ((0,p.2,0) : Args (Ambient (n+1)))
  let y := ((rho p.2,0,p.2) : Args (Ambient (n+1)))
  (-1 : ℝ) * D (1,0,0) * axial p.1.2.1 - -1 * D (0,p.1.2.2,0) - D (0,0,p.1.2.1) +
    H x y + H y x

def constant (φ : SphericalDatum n) (p : Evaluation n) :=
  let y := ((rho p.2,0,p.2) : Args (Ambient (n+1)))
  fderiv ℝ (fderiv ℝ φ) p.1 y y - -1 * fderiv ℝ φ p.1 (1,0,0) * p.1.1

def drift (φ : SphericalDatum n) (p : Evaluation n) :=
  (-1:ℝ) * -rho p.2 * (fderiv ℝ φ p.1 (1,0,0) * rho p.2 +
    fderiv ℝ φ p.1 (0,0,p.2))

def majorant (φ : SphericalDatum n) (p : Evaluation n) :=
  max (max |φ p.1| ((-φ p.1)⁻¹)) (max (max (linear φ p) (constant φ p)) |drift φ p|)

namespace Data

variable {φ : SphericalDatum n} (h : Data a b φ)
include h

theorem uniform_strict : ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ (evaluations n a b), spatial φ p ≤ -ε := by
  rcases (evaluations n a b).eq_empty_or_nonempty with he | he
  · exact ⟨1,one_pos,by simp [he]⟩
  have hc : ContinuousOn (spatial φ) (evaluations n a b) := by
    intro p hp
    have hu := h.smooth p.1 hp.1
    have hD := ((hu.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)).continuousAt
    have hv : ContinuousAt (fun y : Evaluation n => ((0,y.2,0) : Args (Ambient (n+1)))) p :=
      by fun_prop
    exact ((hu.continuousAt.comp continuousAt_fst).add
      (((hD.comp continuousAt_fst).clm_apply hv).clm_apply hv)).continuousWithinAt
  obtain ⟨p,hp,hm⟩ := (compact_evaluations n a b).exists_isMaxOn he hc
  exact ⟨-spatial φ p,neg_pos.mpr (h.hessian _ hp),fun q hq => by rw [neg_neg]; exact hm hq⟩

set_option maxHeartbeats 600000 in
theorem uniform : ∃ C : ℝ, 1 ≤ C ∧ ∀ p ∈ (evaluations n a b), majorant φ p ≤ C := by
  obtain ⟨C,hC,hφ⟩ := compact_argument_bounds (a:=1) (b:=cosh b)
    (compact_annulus n a b) (HyperbolicMotion.compact n 0 b)
    h.smooth (fun p hp => (h.negative p hp).ne)
  let g (p : Evaluation n) := max (max (linear φ p) (constant φ p)) |drift φ p|
  have hc : ContinuousOn g (evaluations n a b) := by
    intro p hp
    have hu := h.smooth p.1 hp.1
    have hv := hu.fderiv_right (m:=∞) (by simp)
    have hw := hv.fderiv_right (m:=∞) (by simp)
    have h₁ : ContinuousAt (fun q : Evaluation n => fderiv ℝ φ q.1) p :=
      hv.continuousAt.comp continuousAt_fst
    have h₂ : ContinuousAt (fun q : Evaluation n => fderiv ℝ (fderiv ℝ φ) q.1) p :=
      hw.continuousAt.comp continuousAt_fst
    apply ContinuousAt.continuousWithinAt
    change ContinuousAt (fun q : Evaluation n => max (max (linear φ q) (constant φ q)) |drift φ q|) p
    unfold linear constant drift rho axial
    dsimp only
    fun_prop
  obtain ⟨B,hB⟩ := (compact_evaluations n a b).bddAbove_image hc
  refine ⟨max C B,le_max_of_le_left hC,fun p hp => ?_⟩
  obtain ⟨hu,hv⟩ := hφ p.1 hp.1
  refine max_le (le_max_of_le_left (max_le hu ?_)) (le_max_of_le_right (hB ⟨p,hp,rfl⟩))
  rw [inv_neg]
  exact (neg_le_abs _).trans hv

end Data

end DeSitterMotion

end ParabolicCurvature.Evolution
