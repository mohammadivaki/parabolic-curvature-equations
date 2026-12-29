import ParabolicCurvature.SpectralMatrix
import ParabolicCurvature.RootSpeed

/-! # The speed on strict support jets from the elementary invariants -/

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


open Analysis

variable {f : PrescribedData n} {z : Point n} {r : Fin n → ℝ} {e : Fin n → Ambient n}

namespace SpectralLift

def jetInvariants (z : Point n) : Fin n → ℝ :=
  fun i ↦ radiusPolynomial (n-(i.val+1)) z / radiusPolynomial n z

theorem jet_smooth (hz : z ∈ rootDomain n) :
    ContDiffAt ℝ ∞ jetInvariants z :=
  contDiffAt_pi.mpr fun _ ↦ (radiusPolynomial_smooth _ hz).div (radiusPolynomial_smooth n hz)
    (radiusPolynomial_pos le_rfl hz).ne'

theorem jet_eq (he : Newton.Frame (unitNormal z) e) (hr : r ∈ gammaPlus n)
    {U : unitary (Evolution.SqMat n)}
    (hd : compression z e = U.val * Matrix.diagonal r * star U.val) :
    jetInvariants z = elementaryInvariants (fun i ↦ (r i)⁻¹) := by
  ext i
  rw [jetInvariants,radiusPolynomial_eq he hd,radiusPolynomial_eq he hd,elementaryInvariants]
  exact ((eq_div_iff (ChristoffelMinkowski.pk_pos le_rfl hr).ne').mpr
    (ChristoffelMinkowski.pk_inv_mul_top (show i.val+1 ≤ n from i.isLt) hr)).symm

theorem jet_positive (h : SpectralLift F g) (hF : Assumption31i F) (hz : z ∈ rootDomain n) :
    0 < g (jetInvariants z) := by
  obtain ⟨r,hr,e,he,hd⟩ := root_principal hz
  rw [jet_eq he hr (U:=1) (by simpa using hd),(h _ (gammaPlus_inv hr)).2]
  exact hF.positive _ (gammaPlus_inv hr)

theorem composition_smooth (h : SpectralLift F g) (hz : z ∈ rootDomain n) :
    ContDiffAt ℝ ∞ (g ∘ jetInvariants) z := by
  refine ContDiffAt.comp z ?_ (jet_smooth hz)
  obtain ⟨r,hr,e,he,hd⟩ := root_principal hz
  rw [jet_eq he hr (U:=1) (by simpa using hd)]
  exact (h _ (gammaPlus_inv hr)).1

def speed (g : (Fin n → ℝ) → ℝ) (L : Law) (f : PrescribedData n) (z : Point n) :=
  L.speed (g (jetInvariants z)) (f (z.1.2.1,position z,z.1.1))

theorem spectral (h : SpectralLift F g) (L : Law) (f : PrescribedData n) :
    SpectralRepresents L F f (speed g L f) (rootDomain n) := by
  refine ⟨fun _ hz ↦ hz.1,fun _ hz ↦ hz.2.1,fun _ hz ↦ root_principal hz,?_⟩
  intro z _ e he r hr U hd
  rw [speed,jet_eq he hr hd,(h _ (gammaPlus_inv hr)).2]

theorem extended (h : SpectralLift F g) (hF : Assumption31i F) (L : Law)
    (hp : ∀ s : ℝ, 0 < s → ∀ x : Ambient n, x ≠ 0 → ∀ u : Ambient n, u ≠ 0 → 0 < f (s,x,u))
    (hs : ∀ s : ℝ, 0 < s → ∀ x : Ambient n, x ≠ 0 → ∀ u : Ambient n, u ≠ 0 →
      ContDiffAt ℝ ∞ f (s,x,u)) :
    ExtendedSpeed L F f (speed g L f) (rootDomain n) := by
  refine ⟨rootDomain_contains n,rootDomain_open n,?_,h.spectral L f⟩
  intro z hz
  have hn := position_ne_zero hz.1 hz.2.1
  have hf : ContDiffAt ℝ ∞ (fun w : Point n ↦ f (w.1.2.1,position w,w.1.1)) z :=
    (hs _ hz.2.1 _ hn _ hz.1).comp z
      (contDiffAt_fst.snd.fst.prodMk ((root_position_smooth hz).prodMk contDiffAt_fst.fst))
  apply ContDiffAt.contDiffWithinAt
  cases L with
  | reciprocal =>
    exact ((h.composition_smooth hz).inv (h.jet_positive hF hz).ne').sub
      (hf.inv (hp _ hz.2.1 _ hn _ hz.1).ne')
  | direct => exact hf.sub (h.composition_smooth hz)

end SpectralLift

theorem HasSpectralLift.extended (h : HasSpectralLift F) (hF : Assumption31i F) (L : Law)
    (hp : ∀ s : ℝ, 0 < s → ∀ x : Ambient n, x ≠ 0 → ∀ u : Ambient n, u ≠ 0 → 0 < f (s,x,u))
    (hs : ∀ s : ℝ, 0 < s → ∀ x : Ambient n, x ≠ 0 → ∀ u : Ambient n, u ≠ 0 →
      ContDiffAt ℝ ∞ f (s,x,u)) :
    ∃ G Ω, ExtendedSpeed L F f G Ω := by
  obtain ⟨g,hg⟩ := h
  exact ⟨_,_,hg.extended hF L hp hs⟩

end ParabolicCurvature
