import ParabolicCurvature.MatrixSpeed
import ParabolicCurvature.StructureRoot
import ChristoffelMinkowski.MatrixSpeed

/-! # Smooth symmetric functions of the elementary invariants -/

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


def elementaryInvariants (κ : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ pk (i.val+1) κ

/-- Smooth factorization through the elementary symmetric polynomials,
only at coefficient vectors arising from positive principal curvatures. -/
def SpectralLift (F g : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ κ ∈ gammaPlus n, ContDiffAt ℝ ∞ g (elementaryInvariants κ) ∧ g (elementaryInvariants κ) = F κ

def HasSpectralLift (F : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ g, SpectralLift F g

open Evolution

namespace SpectralLift

def mixedInvariants (A : Mat n) : Fin n → ℝ :=
  fun i ↦ matrixPk (i.val+1) A

def mixed (g : (Fin n → ℝ) → ℝ) (A : Mat n) : ℝ := g (mixedInvariants A)

theorem principal {A : Mat n} (ha : PrincipalMatrix κ A) :
    mixedInvariants A = elementaryInvariants κ :=
  funext fun _ ↦ ha.matrixPk_eq _

theorem diagonal (κ : Fin n → ℝ) :
    mixedInvariants (entries (Matrix.diagonal κ)) = elementaryInvariants κ :=
  principal ⟨1,1,one_mul _,by rw [mul_one,one_mul]; rfl⟩

theorem mixed_spectral (h : SpectralLift F g) : IsSpectral (mixed g) F := by
  intro r hr U
  have hh : PrincipalMatrix r (entries (U.val * Matrix.diagonal r * star U.val)) := by
    refine ⟨U.val,star U.val,U.property.2,?_⟩
    change U.val * Matrix.diagonal r * star U.val * U.val = _
    rw [mul_assoc _ (star U.val),U.property.1,mul_one]
  rw [mixed,principal hh,(h r hr).2]

theorem mixed_similarity (h : SpectralLift F g) : MixedSpectral (mixed g) F := by
  intro r hr A P hu hp
  have hh : PrincipalMatrix r (entries A) := by
    refine ⟨P⁻¹,P,Matrix.nonsing_inv_mul P hu,?_⟩
    change A * P⁻¹ = P⁻¹ * Matrix.diagonal r
    calc
      _ = P⁻¹ * (P * A) * P⁻¹ := by rw [← mul_assoc,Matrix.nonsing_inv_mul P hu,one_mul]
      _ = _ := by rw [hp,mul_assoc,mul_assoc,Matrix.mul_nonsing_inv P hu,mul_one]
  rw [mixed,principal hh,(h r hr).2]

theorem mixed_smooth (h : SpectralLift F g) (hκ : κ ∈ gammaPlus n) :
    ContDiffAt ℝ ∞ (mixed g) (entries (Matrix.diagonal κ)) := by
  have hs : ContDiffAt ℝ ∞ g (mixedInvariants (entries (Matrix.diagonal κ))) := by
    rw [diagonal]
    exact (h κ hκ).1
  exact hs.comp _ (f:=mixedInvariants) (contDiffAt_pi.mpr fun i ↦ (matrixPk_smooth _).contDiffAt)

theorem mixed_derivative (h : SpectralLift F g) (hF : Assumption31i F)
    (hκ : κ ∈ gammaPlus n) (Y : Mat n) :
    D Y (mixed g) (entries (Matrix.diagonal κ)) = ∑ i, partialCurvature F κ i * Y i i := by
  let v := Newton.diagonal Y
  let d : Fin n → ℝ := fun i ↦ fderiv ℝ (pk (i.val+1)) κ v
  let A := entries (Matrix.diagonal κ)
  have hl : HasDerivAt (fun t : ℝ ↦ mixedInvariants (A + t • Y)) d 0 :=
    hasDerivAt_pi.mpr fun i ↦ pk_prime κ Y (i.val+1)
  have hr : HasDerivAt (fun t : ℝ ↦ elementaryInvariants (κ + t • v)) d 0 :=
    hasDerivAt_pi.mpr fun i ↦
      (diff (sigma_smooth n (i.val+1)).contDiffAt).hasFDerivAt.hasLineDerivAt v
  have hg := (diff (h κ hκ).1).hasFDerivAt
  have hl' := hg.comp_hasDerivAt_of_eq 0 hl (by simp [A,diagonal])
  have hr' := hg.comp_hasDerivAt_of_eq 0 hr (by simp)
  have h₁ := (diff (h.mixed_smooth hκ)).hasFDerivAt.hasLineDerivAt Y
  have h₂ := (diff (hF.smooth _ hκ)).hasFDerivAt.hasLineDerivAt v
  have ht : Tendsto (fun t : ℝ ↦ κ + t • v) (𝓝 0) (𝓝 κ) := by
    have hc : Continuous (fun t : ℝ ↦ κ + t • v) := by fun_prop
    simpa using hc.tendsto 0
  have he : (fun t : ℝ ↦ F (κ + t • v)) =ᶠ[𝓝 0]
      g ∘ (fun t : ℝ ↦ elementaryInvariants (κ + t • v)) := by
    filter_upwards [ht.eventually ((gammaPlus_open n).eventually_mem hκ)] with _ hx
    exact (h _ hx).2.symm
  exact ((h₁.unique hl').trans ((hr'.congr_of_eventuallyEq he).unique h₂)).trans
    (derivative_partial_sum _ _ _)

theorem mixed_homogeneous (h : SpectralLift F g) (hF : Assumption31i F)
    (hκ : κ ∈ gammaPlus n) :
    ∀ᶠ t : ℝ in 𝓝 1, mixed g (t • entries (Matrix.diagonal κ)) =
      t * mixed g (entries (Matrix.diagonal κ)) := by
  filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
  have he : t • entries (Matrix.diagonal κ) = entries (Matrix.diagonal (t • κ)) := by
    ext i j
    simp [entries,diagonal_apply,mul_ite]
  have hp : t • κ ∈ gammaPlus n := fun i ↦ mul_pos ht (hκ i)
  rw [he,h.mixed_spectral.diagonal_eq hp,h.mixed_spectral.diagonal_eq hκ]
  exact hF.homogeneous _ hκ t ht

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

def curvature {c : Chart n U V} (h : SpectralLift F g) (hF : Assumption31i F)
    (hf : c.Frame) (hκ : c.κ ∈ gammaPlus n) (Φ : ℝ → ℝ)
    (hs : ∀ x : ℝ, 0 < x → ContDiffAt ℝ ∞ Φ x) : Curvature c where
  F := mixed g
  Φ := Φ
  w := partialCurvature F c.κ
  smooth := by rw [Curvature.frame_entries hf]; exact h.mixed_smooth hκ
  outer := by
    rw [Curvature.frame_entries hf,h.mixed_spectral.diagonal_eq hκ]
    exact hs _ (hF.positive _ hκ)
  homogeneous := by
    rw [Curvature.frame_entries hf]
    exact h.mixed_homogeneous hF hκ
  diagonal := by
    rw [Curvature.frame_entries hf]
    exact h.mixed_derivative hF hκ

theorem matrixSpeed (h : SpectralLift F g) (hF : Assumption31i F) {Φ : ℝ → ℝ}
    (hs : ∀ x : ℝ, 0 < x → ContDiffAt ℝ ∞ Φ x) : MatrixSpeed F Φ :=
  fun _ hf hκ ↦ ⟨h.curvature hF hf hκ Φ hs,rfl,h.mixed_spectral,h.mixed_similarity⟩

end SpectralLift

theorem HasSpectralLift.matrixSpeed (h : HasSpectralLift F) (hF : Assumption31i F)
    {Φ : ℝ → ℝ} (hs : ∀ x : ℝ, 0 < x → ContDiffAt ℝ ∞ Φ x) : MatrixSpeed F Φ := by
  obtain ⟨g,hg⟩ := h
  exact hg.matrixSpeed hF hs

end ParabolicCurvature
