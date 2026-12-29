import ParabolicCurvature.CurvedConformal

/-! # Conformal height near the limiting direction -/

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

namespace Chord

theorem height_radial (Z : Geometry n m a b) (H : R.LongTime a b u s) (ht : 0 ≤ t) :
    ∀ {r : ℝ}, 0 < r → ∀ v, Z.height (u t) (r • v) = Z.height (u t) v := by
  intro r hr v
  have hh := (H.global _ (add_pos_of_nonneg_of_pos ht one_pos)).radial t
    ⟨ht,(lt_add_one _).le⟩
  exact congrArg Z.conformal (Recovery.scale_of_radial hh hr v)

theorem scale_second (hs : ∀ {r : ℝ}, 0 < r → ∀ v, s (r • v) = s v)
    {r : ℝ} (hr : 0 < r) (v : Ambient n) :
    r ^ 2 • fderiv ℝ (fderiv ℝ s) (r • v) = fderiv ℝ (fderiv ℝ s) v := by
  rw [sq,mul_smul,← fderiv_comp_smul]
  change ((r • fderiv ℝ (fun x => fderiv ℝ s (r • x))) v) = _
  rw [← fderiv_const_smul_field]
  have he : r • (fun x => fderiv ℝ s (r • x)) = fderiv ℝ s :=
    funext (Recovery.scale_derivative hs hr)
  rw [he]

theorem height_along (H : R.LongTime a b u s) (Z : Geometry n m a b)
    {φ : ℕ → ℝ} (hφ : ∀ i, 0 ≤ φ i) (hlim : Tendsto φ atTop atTop)
    {p : ℕ → Directions n} (hp : Tendsto p atTop (𝓝 x)) :
    Along (fun i => (p i).val) x.val (fun i => Z.height (u (φ i))) (Z.height s) := by
  have hp' : Tendsto (fun i => (p i).val) atTop (𝓝 x.val) :=
    continuous_subtypeVal.continuousAt.tendsto.comp hp
  have A := radial_along H φ hφ hlim _ (fun i => (p i).prop) _ x.prop hp'
  exact A.comp Z.conformal (fun i => Z.conformal_smooth (H.height _ (hφ i) _))
    (Z.conformal_smooth (H.stationary.height _))

theorem radial_zero (H : R.LongTime a b u s) (x : Directions n) :
    fderiv ℝ s x.val x.val = 0 := by
  have A := radial_along H (fun i => i) Nat.cast_nonneg tendsto_natCast_atTop_atTop
    (fun _ => x.val) (fun _ => x.prop) x.val x.prop tendsto_const_nhds
  have hd : Tendsto (fun i : ℕ => fderiv ℝ (u i) x.val x.val) atTop
      (𝓝 (fderiv ℝ s x.val x.val)) :=
    (show Continuous (fun f : Ambient n →L[ℝ] ℝ => f x.val) from
      continuous_id.clm_apply continuous_const).continuousAt.tendsto.comp A.derivative.values
  refine tendsto_nhds_unique hd (tendsto_const_nhds.congr' ?_)
  refine Eventually.of_forall fun i => ?_
  have hi := Nat.cast_nonneg (α:=ℝ) i
  have ht : (i:ℝ) ∈ Icc 0 (i+1 : ℝ) := ⟨hi,(lt_add_one _).le⟩
  have hw := H.global _ (add_pos_of_nonneg_of_pos hi one_pos)
  exact (Recovery.radial_zero (fun hr => Recovery.scale_of_radial (hw.radial _ ht) hr)
    (hw.smooth ht) x).symm

theorem slope_eq (hs : Newton.Smooth s) (hr : s x.val ∈ Icc a b)
    (hz : fderiv ℝ s x.val x.val = 0) (Z : Geometry n m a b) :
    (toDual ℝ (Ambient n)).symm (fderiv ℝ (Z.height s) x.val) =
      (Z.θ (s x.val))⁻¹ • grad s x.val := by
  rw [Z.height_linear hs hr,grad,hz,zero_smul,sub_zero,real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere,one_pow,one_smul,map_smul]

theorem slope_lt_one (H : R.LongTime a b u s) (ht : Z.Tilt R)
    (x : Directions n) (hm : m.σ = -1) :
    ‖fderiv ℝ (Z.height s) x.val‖ < 1 := by
  have hr := H.stationary.height x
  have h := ht.regular (x:=x) H.stationary.smooth (H.stationary.admissible x) hr
  have hh := h.spacelike
  rw [Geometry.denom,hm,real_inner_self_eq_norm_sq] at hh
  have hθ := Z.positive _ hr
  rw [← (toDual ℝ (Ambient n)).symm.norm_map,
    slope_eq H.stationary.smooth hr (radial_zero H x),norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hθ.le),inv_mul_lt_iff₀ hθ,mul_one]
  exact (sq_lt_sq₀ (norm_nonneg _) hθ.le).mp (by linarith)

end Chord

end ParabolicCurvature.Analysis.Polar
