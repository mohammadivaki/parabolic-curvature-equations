import ParabolicCurvature.CurvedChordVelocity

/-! # Evolution of the signed squared chord in conformal coordinates -/

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis.Polar

open LabelFlow Continuation Space InnerProductSpace

variable {n : ℕ} {a b T t : ℝ} {F : (Fin n → ℝ) → ℝ}
    {u w : ℝ → Ambient n → ℝ} {s : Ambient n → ℝ}
    {m : CurvedLaw} {R : RadialEquation F m} {Z : Geometry n m a b}
    {x : Directions n}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

namespace Motion

variable (P : Motion Z R (Ici 0) u)

/-- Squared chord in the product of the angular and conformal radial coordinates.
In de Sitter space this expression has a minus sign. -/
def chord (w : ℝ → Ambient n → ℝ) (y z : Directions n) (t : ℝ) :=
  ‖P.M t y.val - P.M t z.val‖^2 + m.σ * (P.altitude w y t - P.altitude w z t)^2

def error (w : ℝ → Ambient n → ℝ) (y z : Directions n) (t : ℝ) :=
  P.altitude w z t - P.altitude w y t -
    fderiv ℝ (Z.height (w t)) (P.M t y.val) (P.M t z.val - P.M t y.val)

theorem chord_derivative (H : R.LongTime a b u s) (A : Path Z R (Ici 0) u w)
    (ht : 0 ≤ t) (y z : Directions n) :
    HasDerivAt (P.chord w y z)
      (-2 * m.σ * (deriv (P.altitude w y) t * P.error w y z t +
        deriv (P.altitude w z) t * P.error w z y t)) t := by
  obtain ⟨hy,_,hp⟩ := P.conformal_motion H A ht y
  obtain ⟨hz,_,hq⟩ := P.conformal_motion H A ht z
  apply (((hp.sub hq).norm_sq).add
    (((hy.hasDerivAt.sub hz.hasDerivAt).pow 2).const_mul m.σ)).congr_deriv
  have hi (x : Ambient n) (L : Ambient n →L[ℝ] ℝ) :
      ⟪x,(toDual ℝ (Ambient n)).symm L⟫ = L x := by
    rw [real_inner_comm,toDual_symm_apply]
  simp only [inner_sub_right,real_inner_smul_right,Pi.sub_apply,hi,Nat.cast_ofNat,Nat.reduceSub,pow_one,error,map_sub]
  ring

theorem chord_bound (H : R.LongTime a b u s) (A : Path Z R (Ici 0) u w)
    (ht : 0 ≤ t) (y z : Directions n) {c M : ℝ} (hc : 0 < c) (hM : 0 < M)
    (hb : c * ‖P.M t y.val - P.M t z.val‖^2 ≤ P.chord w y z t)
    (hy : |P.error w y z t| ≤ M * ‖P.M t y.val - P.M t z.val‖^2)
    (hz : |P.error w z y t| ≤ M * ‖P.M t y.val - P.M t z.val‖^2) :
    0 ≤ deriv (P.chord w y z) t + (2*M/c * m.orientation *
      (deriv (P.altitude w y) t + deriv (P.altitude w z) t)) * P.chord w y z t := by
  let d := ‖P.M t y.val - P.M t z.val‖^2
  have ha (p q : Directions n) (h : |P.error w p q t| ≤ M * d) :
      m.σ * (deriv (P.altitude w p) t * P.error w p q t) ≤
        m.orientation * deriv (P.altitude w p) t * (M * d) := by
    have hh := (P.conformal_motion H A ht p).2.1
    have hσ : |m.σ| = 1 := by cases m <;> simp [CurvedLaw.σ]
    have ho : |m.orientation| = 1 := by cases m <;> simp [CurvedLaw.orientation]
    have hder : |deriv (P.altitude w p) t| = m.orientation * deriv (P.altitude w p) t := by
      simpa only [abs_mul,ho,one_mul] using abs_of_nonneg hh
    apply (le_abs_self _).trans
    rw [abs_mul,hσ,one_mul,abs_mul,hder]
    exact mul_le_mul_of_nonneg_left h hh
  have h₁ := ha y z hy
  have h₂ := ha z y hz
  have he : 0 ≤ 2*M/c * m.orientation *
      (deriv (P.altitude w y) t + deriv (P.altitude w z) t) := by
    rw [mul_assoc,mul_add]
    exact mul_nonneg (by positivity) (add_nonneg (P.conformal_motion H A ht y).2.1
      (P.conformal_motion H A ht z).2.1)
  have h₃ := mul_le_mul_of_nonneg_left hb he
  rw [(P.chord_derivative H A ht y z).deriv]
  apply le_trans _ (add_le_add_right h₃ _)
  change 0 ≤ _ + _ * (c*d)
  field_simp
  linarith only [h₁,h₂]

end Motion

end ParabolicCurvature.Analysis.Polar
