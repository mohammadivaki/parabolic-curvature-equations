import ParabolicCurvature.PolarConcavity
import ParabolicCurvature.PolarTilt
import ParabolicCurvature.QuadFrames
import ParabolicCurvature.DeSitterExistence

/-! # The de Sitter problem of Section 5.3 -/

noncomputable section
open Real Set
open scoped ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature
open Analysis Analysis.Polar Evolution

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

variable {n : ℕ} {a b c q : ℝ} {F : (Fin n → ℝ) → ℝ} {ψ : Ambient (n+1) → ℝ}

def deSitterPowerModel (hF : Assumption31i F) (ha : 0 < a) (hab : a < b)
    (hc : 0 < c) (hψ : HyperbolicTest ψ q) : DeSitterPowerModel F ψ q a b c := by
  let H := power_source hψ hc
  let R := radial hF cosh_warping H
  let Z := deSitterPower n a b
  have ht : Z.Tilt R := radial_tilt (Z:=Z) hF cosh_warping H
  have hp : Z.Principal R := radial_principal (Z:=Z) hF cosh_warping H
    (lorentzian_quadric (m:=.deSitterPower) rfl a b) (fun _ _ => congrFun Real.deriv_cosh _)
  have he : R.PowerGeometry ψ q a b c := power_critical hF hψ hc ha b
  have hd : ∀ s : Ambient n → ℝ, Newton.Smooth s → ∀ x : Directions n, data s x.val ∈ R.Ω →
      s x.val ∈ Icc a b → R.f (data s x.val) =
        c * (cosh (s x.val) / R.v (data s x.val)) ^ (1-q) * ψ (Z.normal s x.val) :=
    fun s _ x _ _ => power_datum a b ψ q c s x
  have hi : Icc a b ⊆ Ioi 0 := fun _ h => ha.trans_le h.1
  let jets := graphJets (R:=R) (L:=1) cosh_warping hi (inv_pos.mpr (cosh_pos b)) rfl rfl
    (cosh_tilt_bound (m:=.deSitterPower) rfl)
  let frames := frames_deSitterPower hF hψ hab he ht hp hd (radial_continuous hF cosh_warping H)
  exact { R := R
          P := JetParameters .deSitterPower cosh n a b (cosh b)⁻¹ 1
          U := FrameSpace n
          coordinates := ⟨he,power_matrices hF cosh_warping H,jets,ht,hp,hd,frames⟩ }

/-- Theorem 3.16. The inner sphere may have any positive radius. -/
theorem theorem_3_16 (hF : Assumption39 F) (hq : q < 0) (hψ : HyperbolicTest ψ q) :
    ∃ c : ℝ, 0 < c ∧ ∃ M : DeSitterSurface n,
      ∀ x : Directions n, F (M.κ x) = c * (M.s x) ^ (1-q) * ψ (M.ν x.val) :=
  theorem_3_16_of_radial hF one_pos hq hψ fun _ _ hab hc _ _ =>
    ⟨deSitterPowerModel hF.toAssumption31i one_pos hab hc hψ⟩

end ParabolicCurvature
