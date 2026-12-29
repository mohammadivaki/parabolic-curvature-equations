import ParabolicCurvature.SpectralMatrix
import ParabolicCurvature.CurvatureTrace
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Reduction to Schwarz's theorem for permutation invariants -/

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff
open ChristoffelMinkowski (pk)
open ChristoffelMinkowski.Pinching (matrixPk PrincipalMatrix matrixPk_smooth pk_prime)
open ChristoffelMinkowski.Spherical

namespace ParabolicCurvature

variable {n : ℕ} {κ : Fin n → ℝ} {F g : (Fin n → ℝ) → ℝ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000


/-- The global symmetric-group case of Schwarz's smooth invariant function
theorem. The elementary symmetric polynomials generate the invariant ring. -/
def SchwarzFactorization (n : ℕ) : Prop :=
  ∀ H : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ H →
    (∀ x, ∀ σ : Equiv.Perm (Fin n), H (x ∘ σ) = H x) →
    ∃ g : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ ∀ x, g (elementaryInvariants x) = H x

namespace SchwarzFactorization

open Real
open scoped Classical

/-- After normalization to product one, the cutoff does not change F.
Near each boundary point of the positive cone it is identically zero. -/
def cutoff (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  if x ∈ gammaPlus n then smoothTransition (2 * sigma n x - 1) * F x else 0

theorem cutoff_symmetric (hF : Assumption31i F) (x : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : cutoff F (x ∘ σ) = cutoff F x := by
  have he : x ∘ σ ∈ gammaPlus n ↔ x ∈ gammaPlus n := by
    refine ⟨fun h i ↦ ?_,fun h i ↦ h (σ i)⟩
    simpa using h (σ.symm i)
  by_cases hx : x ∈ gammaPlus n
  · rw [cutoff,cutoff,ite_eq_left (he.mpr hx),ite_eq_left hx,sigma_symmetric,hF.symmetric _ hx]
  rw [cutoff,cutoff,ite_eq_right (mt he.mp hx),ite_eq_right hx]

theorem cutoff_smooth (hF : Assumption31i F) : ContDiff ℝ ∞ (cutoff F) := by
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  by_cases hx : x ∈ gammaPlus n
  · have hs : ContDiffAt ℝ ∞ (fun x : Fin n → ℝ ↦ smoothTransition (2 * sigma n x - 1)) x :=
      smoothTransition.contDiff.contDiffAt.comp x (f:=fun y ↦ 2 * sigma n y - 1)
        ((contDiffAt_const.mul (sigma_smooth n n).contDiffAt).sub contDiffAt_const)
    apply (hs.mul (hF.smooth _ hx)).congr_of_eventuallyEq
    filter_upwards [(gammaPlus_open n).eventually_mem hx] with y hy
    exact ite_eq_left hy
  apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
  by_cases hn : ∃ i, x i < 0
  · obtain ⟨i,hi⟩ := hn
    filter_upwards [(continuous_apply i).continuousAt.eventually (gt_mem_nhds hi)] with y hy
    exact ite_eq_right (fun h : y ∈ gammaPlus n ↦ not_lt_of_ge (h i).le hy)
  have he : ∃ i, x i = 0 := by
    by_contra h
    exact hx fun i ↦ lt_of_le_of_ne (le_of_not_gt fun hi ↦ hn ⟨i,hi⟩)
      (fun hi ↦ h ⟨i,hi.symm⟩)
  obtain ⟨i,hi⟩ := he
  have ht : sigma n x = 0 :=
    (ChristoffelMinkowski.pk_top x).trans (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  have hh : sigma n x < 1 / 2 := by rw [ht]; norm_num
  filter_upwards [(sigma_smooth n n).continuous.continuousAt.eventually
    (gt_mem_nhds hh)] with y hy
  have hv : sigma n y < 1 / 2 := hy
  simp [cutoff,smoothTransition.zero_of_nonpos (show 2 * sigma n y - 1 ≤ 0 by linarith)]

theorem cutoff_unit (hκ : κ ∈ gammaPlus n) (hu : sigma n κ = 1) :
    cutoff F κ = F κ := by
  rw [cutoff,ite_eq_left hκ,hu,smoothTransition.one_of_one_le (by norm_num),one_mul]

/-- Divide the principal curvatures by their geometric mean. The j-th
invariant is divided by its j-th power. -/
def scale (i : Fin n) (v : Fin n → ℝ) : ℝ := (v i)^((n:ℝ)⁻¹)

def rescale (i : Fin n) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ (scale i v)⁻¹ ^ (j.val+1) * v j

theorem scale_pos {i : Fin n} {v : Fin n → ℝ} (hv : 0 < v i) : 0 < scale i v :=
  Real.rpow_pos_of_pos hv _

theorem scale_smooth {i : Fin n} {v : Fin n → ℝ} (hv : 0 < v i) :
    ContDiffAt ℝ ∞ (scale i) v :=
  (contDiff_apply ℝ _ i).contDiffAt.rpow_const_of_ne hv.ne'

theorem rescale_smooth {i : Fin n} {v : Fin n → ℝ} (hv : 0 < v i) :
    ContDiffAt ℝ ∞ (rescale i) v := by
  apply contDiffAt_pi.mpr
  intro j
  exact (((scale_smooth hv).inv (scale_pos hv).ne').pow _).mul
    (contDiff_apply ℝ _ j).contDiffAt

theorem rescale_eq (i : Fin n) (x : Fin n → ℝ) :
    rescale i (elementaryInvariants x) =
      elementaryInvariants ((scale i (elementaryInvariants x))⁻¹ • x) := by
  ext j
  exact (sigma_homogeneous (j.val+1) x _).symm

theorem spectralLift (h : SchwarzFactorization n) (hF : Assumption31i F) :
    HasSpectralLift F := by
  have hn : 0 < n := by exact_mod_cast hF.dimension_pos
  let i : Fin n := ⟨n-1,by omega⟩
  have hi : i.val+1 = n := by dsimp [i]; omega
  obtain ⟨g,hg,he⟩ := h (cutoff F) (cutoff_smooth hF) (cutoff_symmetric hF)
  refine ⟨fun v ↦ scale i v * g (rescale i v),fun x hx ↦ ?_⟩
  have htop : elementaryInvariants x i = sigma n x := by
    rw [elementaryInvariants,hi]
    rfl
  have hv : 0 < elementaryInvariants x i := htop.symm ▸ sigma_pos le_rfl hx
  have hs := scale_pos hv
  refine ⟨(scale_smooth hv).mul (hg.contDiffAt.comp _ (rescale_smooth hv)),?_⟩
  have hu : sigma n ((scale i (elementaryInvariants x))⁻¹ • x) = 1 := by
    rw [sigma_homogeneous,inv_pow,scale,rpow_inv_natCast_pow hv.le hn.ne',htop,
      inv_mul_cancel₀ (sigma_pos le_rfl hx).ne']
  dsimp only
  rw [rescale_eq,he,cutoff_unit (gammaPlus_smul hx (inv_pos.mpr hs)) hu,
    hF.homogeneous _ hx _ (inv_pos.mpr hs),mul_inv_cancel_left₀ hs.ne']

end SchwarzFactorization

end ParabolicCurvature
