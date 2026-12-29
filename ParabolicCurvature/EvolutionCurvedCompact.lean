import ParabolicCurvature.NormalBounds
import ParabolicCurvature.EvolutionCurvedGeometry

/-! # The compact set in Lemma 5.1 and strictness of (3.1)

The unit normal and each tangent vector have bounded last coordinate.
In the hyperbolic case this restricts the de Sitter Gauss image to a
compact subset. All bounds below are obtained on the resulting compact
set independently of the motion. -/
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Evolution

open RoundSphere

variable {n : ℕ} {a b C ε : ℝ} {F : (Fin n → ℝ) → ℝ}

/-- Bounds for the value of the prescribed function and its reciprocal
on the compact set of support, position and normal variables. -/
theorem compact_argument_bounds {Ω N : Set (Ambient (n+1))} (hΩ : IsCompact Ω)
    (hN : IsCompact N) {φ : SphericalDatum n}
    (hs : ∀ p ∈ Icc a b ×ˢ (Ω ×ˢ N), ContDiffAt ℝ ∞ φ p)
    (hn : ∀ p ∈ Icc a b ×ˢ (Ω ×ˢ N), φ p ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p ∈ Icc a b ×ˢ (Ω ×ˢ N), |φ p| ≤ C ∧ |(φ p)⁻¹| ≤ C := by
  obtain ⟨B,_,hB⟩ := lemma_5_1_ii hΩ hN hs 0
  have hi : ∀ p ∈ Icc a b ×ˢ (Ω ×ˢ N), ContDiffAt ℝ ∞ (fun q => (φ q)⁻¹) p :=
    fun p hp => (hs p hp).inv (hn p hp)
  obtain ⟨D,_,hD⟩ := lemma_5_1_ii hΩ hN hi 0
  refine ⟨max 1 (max B D),le_max_left _ _,fun p hp => ?_⟩
  have hb := hB _ hp.1 _ hp.2.1 _ hp.2.2
  have hd := hD _ hp.1 _ hp.2.1 _ hp.2.2
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hb hd
  exact ⟨le_max_of_le_right (le_max_of_le_left hb),le_max_of_le_right (le_max_of_le_right hd)⟩

namespace Zone

variable (Z : Zone n) {φ : SphericalDatum n}

def unit : Set (Ambient (n+1)) :=
  {v | quad Z.K v v = 1 ∧ |axial v| ≤ Z.H}

theorem compact_unit : IsCompact Z.unit := by
  apply (isCompact_closedBall (0 : Ambient (n+1)) (1 + 2 * Z.H)).of_isClosed_subset
  · have hc : Continuous (fun v : Ambient (n+1) => quad Z.K v v) := by
      unfold quad axial; fun_prop
    have hu : Continuous (fun v : Ambient (n+1) => |axial v|) := by
      unfold axial; fun_prop
    exact (isClosed_eq hc continuous_const).inter (isClosed_le hu continuous_const)
  intro v hv
  rw [Metric.mem_closedBall,dist_zero_right,← sq_le_sq₀ (norm_nonneg _)
    (by linarith [Z.outer] : 0 ≤ 1 + 2 * Z.H)]
  have he := hv.1
  rw [quad,real_inner_self_eq_norm_sq] at he
  have hh : axial v ^ 2 ≤ Z.H ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hv.2 _
  rcases Z.sign with h|h <;> rw [h] at he <;> nlinarith only [he,hh,Z.outer]

def arguments : Set (Args (Ambient (n+1))) := Icc Z.m Z.H ×ˢ (Z.region ×ˢ Z.unit)

theorem compact_arguments : IsCompact Z.arguments :=
  isCompact_Icc.prod (Z.compact.prod Z.compact_unit)

abbrev Evaluation (n : ℕ) := Args (Ambient (n+1)) × Ambient (n+1)

def evaluations : Set (Evaluation n) :=
  {p | p.1 ∈ Z.arguments ∧ p.2 ∈ Z.unit ∧ quad Z.K p.2 p.1.2.1 = 0}

theorem compact_evaluations : IsCompact Z.evaluations := by
  have hc : Continuous (fun p : Evaluation n => quad Z.K p.2 p.1.2.1) := by
    unfold quad axial; fun_prop
  have he : Z.evaluations = (Z.arguments ×ˢ Z.unit) ∩
      {p : Evaluation n | quad Z.K p.2 p.1.2.1 = 0} := by
    ext p; simp [evaluations,and_assoc]
  rw [he]
  exact (Z.compact_arguments.prod Z.compact_unit).inter_right (isClosed_eq hc continuous_const)

def spatial (φ : SphericalDatum n) (p : Evaluation n) :=
  Z.K * φ p.1 + fderiv ℝ (fderiv ℝ φ) p.1 (0,p.2,0) (0,p.2,0)

/-- The hypotheses on ϕ = −1/f on its degree zero extension. -/
structure Data (φ : SphericalDatum n) : Prop where
  smooth : ∀ p ∈ Z.arguments, ContDiffAt ℝ ∞ φ p
  negative : ∀ p ∈ Z.arguments, φ p < 0
  hessian : ∀ p ∈ Z.evaluations, Z.spatial φ p < 0

def rho (v : Ambient (n+1)) := -(Z.K * axial v)

def linear (φ : SphericalDatum n) (p : Evaluation n) :=
  let D := fderiv ℝ φ p.1
  let H := fderiv ℝ (fderiv ℝ φ) p.1
  let x := ((0,p.2,0) : Args (Ambient (n+1)))
  let y := ((Z.rho p.2,0,p.2) : Args (Ambient (n+1)))
  D (1,0,0) * axial p.1.2.1 - D (0,p.1.2.2,0) - Z.K * D (0,0,p.1.2.1) +
    H x y + H y x

def constant (φ : SphericalDatum n) (p : Evaluation n) :=
  let y := ((Z.rho p.2,0,p.2) : Args (Ambient (n+1)))
  fderiv ℝ (fderiv ℝ φ) p.1 y y - fderiv ℝ φ p.1 (1,0,0) * p.1.1

def drift (φ : SphericalDatum n) (p : Evaluation n) :=
  Z.K * -Z.rho p.2 * (fderiv ℝ φ p.1 (1,0,0) * Z.rho p.2 +
    fderiv ℝ φ p.1 (0,0,p.2))

def majorant (φ : SphericalDatum n) (p : Evaluation n) :=
  max (max |φ p.1| ((-φ p.1)⁻¹)) (max (max (Z.linear φ p) (Z.constant φ p)) |Z.drift φ p|)

namespace Data

variable {Z} (h : Z.Data φ)
include h

theorem uniform_strict : ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ Z.evaluations, Z.spatial φ p ≤ -ε := by
  rcases Z.evaluations.eq_empty_or_nonempty with he | he
  · exact ⟨1,one_pos,by simp [he]⟩
  have hc : ContinuousOn (Z.spatial φ) Z.evaluations := by
    intro p hp
    have hu := h.smooth p.1 hp.1
    have hD := ((hu.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)).continuousAt
    have hv : ContinuousAt (fun y : Evaluation n => ((0,y.2,0) : Args (Ambient (n+1)))) p :=
      by fun_prop
    exact ((continuousAt_const.mul (hu.continuousAt.comp continuousAt_fst)).add
      (((hD.comp continuousAt_fst).clm_apply hv).clm_apply hv)).continuousWithinAt
  obtain ⟨p,hp,hm⟩ := Z.compact_evaluations.exists_isMaxOn he hc
  exact ⟨-Z.spatial φ p,neg_pos.mpr (h.hessian _ hp),fun q hq => by rw [neg_neg]; exact hm hq⟩

set_option maxHeartbeats 600000 in
theorem uniform : ∃ C : ℝ, 1 ≤ C ∧ ∀ p ∈ Z.evaluations, Z.majorant φ p ≤ C := by
  obtain ⟨C,hC,hφ⟩ := compact_argument_bounds (a:=Z.m) (b:=Z.H) Z.compact Z.compact_unit
    h.smooth (fun p hp => (h.negative p hp).ne)
  let g (p : Evaluation n) := max (max (Z.linear φ p) (Z.constant φ p)) |Z.drift φ p|
  have hc : ContinuousOn g Z.evaluations := by
    intro p hp
    have hu := h.smooth p.1 hp.1
    have hv := hu.fderiv_right (m:=∞) (by simp)
    have hw := hv.fderiv_right (m:=∞) (by simp)
    have h₁ : ContinuousAt (fun q : Evaluation n => fderiv ℝ φ q.1) p :=
      hv.continuousAt.comp continuousAt_fst
    have h₂ : ContinuousAt (fun q : Evaluation n => fderiv ℝ (fderiv ℝ φ) q.1) p :=
      hw.continuousAt.comp continuousAt_fst
    apply ContinuousAt.continuousWithinAt
    change ContinuousAt (fun q : Evaluation n => max (max (Z.linear φ q) (Z.constant φ q)) |Z.drift φ q|) p
    unfold linear constant drift rho axial
    dsimp only
    fun_prop
  obtain ⟨B,hB⟩ := Z.compact_evaluations.bddAbove_image hc
  refine ⟨max C B,le_max_of_le_left hC,fun p hp => ?_⟩
  obtain ⟨hu,hv⟩ := hφ p.1 hp.1
  refine max_le (le_max_of_le_left (max_le hu ?_)) (le_max_of_le_right (hB ⟨p,hp,rfl⟩))
  rw [inv_neg]
  exact (neg_le_abs _).trans hv

end Data
end Zone

end ParabolicCurvature.Evolution
