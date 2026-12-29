import ParabolicCurvature.CompactJets
import ParabolicCurvature.Parabolic

/-! # Comparison of supports with the two round barriers -/
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open scoped RealInnerProductSpace
namespace Analysis

variable {n : ℕ} {a b T : ℝ} {F : (Fin n → ℝ) → ℝ} {f : PrescribedData n}
    {G : Point n → ℝ} {Ω : Set (Point n)} {s : Ambient n → ℝ}
    {L : Law} {u : ℝ → Ambient n → ℝ}

def ball (n : ℕ) {b : ℝ} (hb : 0 < b) : WeakLimit.Support (Ambient n) n where
  s := fun _ => b
  smooth := fun _ => contDiffAt_const
  positive := fun _ => hb
  radii := fun _ _ => b
  ordered := fun _ => monotone_const
  principal := fun u => (principal_constant u hb).2

theorem position_range {B : WeakLimit.Support (Ambient n) n} (hb : B.Strict)
    (hu : ∀ x : Directions n, B.s x.val ≤ b) (x : Directions n) :
    B.s x.val ≤ ‖B.gauss x.val‖ ∧ ‖B.gauss x.val‖ ≤ b := by
  constructor
  · have hh := real_inner_le_norm (B.gauss x.val) x.val
    rwa [B.gauss_normal,unit_norm,mul_one] at hh
  · have hn : B.gauss x.val ≠ 0 := (fromSupport B hb).ne_zero x
    let y : Directions n := ⟨_,angle_unit hn⟩
    have hh : ⟪B.gauss x.val,y.val⟫ ≤ ⟪B.gauss y.val,y.val⟫ := B.embedding_contact hb y x
    rw [B.gauss_normal] at hh
    have he : ⟪B.gauss x.val,y.val⟫ = ‖B.gauss x.val‖ := by
      change ⟪B.gauss x.val,angle (B.gauss x.val)⟫ = _
      rw [angle,real_inner_smul_right,real_inner_self_eq_norm_mul_norm,
        inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hn)]
    exact he.symm.trans_le (hh.trans (hu y))

theorem at_contact {B : WeakLimit.Support (Ambient n) n} (hB : B.Strict)
    (hb : 0 < b) (hu : ∀ x : Directions n, B.s x.val ≤ b) (x : Directions n)
    (hx : B.s x.val = b) :
    B.gauss x.val = b • x.val ∧ ∀ i, B.radii x i ≤ b := by
  constructor
  · have hn := (position_range hB hu x).2
    have hy : ‖B.gauss x.val - b • x.val‖^2 ≤ 0 := by
      rw [norm_sub_sq_real,real_inner_smul_right,B.gauss_normal,hx,
        norm_smul,unit_norm,mul_one,Real.norm_eq_abs,abs_of_pos hb]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hn 2]
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (B.gauss x.val - b • x.val)]))
  · intro i
    have hh := radii_at_maximum B (ball n hb) x (fun y => by
      change B.s y.val - b ≤ B.s x.val - b
      linarith [hu y]) i
    simpa [ball,hx] using hh

theorem contact_speed (R : Represents L F f G Ω) (hF : Assumption31i F)
    (hb : 0 < b) (ht : ∀ x : Directions n, 0 < f (b,b • x.val,x.val) ∧ f (b,b • x.val,x.val) < n/b)
    (hs : Newton.Smooth s) (hi : ∀ x : Directions n, data s x.val ∈ Ω)
    (hu : ∀ x : Directions n, s x.val ≤ b) (x : Directions n) (hx : s x.val = b) :
    G (data s x.val) < 0 := by
  obtain ⟨B,hB,hb'⟩ := support_model hs (fun y => R.strict _ hs y (hi y))
  subst s
  obtain ⟨he,hk⟩ := at_contact hb' hb hu x hx
  have hh : (n:ℝ)/b ≤ F (fun i => (B.radii x i)⁻¹) := by
    rw [← umbilic hF hb]
    exact hF.strictMonoOn.monotoneOn (fun _ => inv_pos.mpr hb)
      (fun i => inv_pos.mpr (hb' x i)) (fun i => inv_anti₀ (hb' x i) (hk i))
  rw [R.value _ (hi x) _ (data_radii B hb' x), data_position, he]
  have hw : (data B.s x.val).1.2.1 = b := hx
  rw [hw]
  have hf := (ht x).2.trans_le hh
  cases L with
  | reciprocal => exact sub_neg.mpr (inv_strictAnti₀ (ht x).1 hf)
  | direct => exact sub_neg.mpr hf

end Analysis
end ParabolicCurvature
