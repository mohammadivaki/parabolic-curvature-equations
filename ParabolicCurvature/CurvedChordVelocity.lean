import ParabolicCurvature.CurvedChordScale

/-! # The purely normal flow in conformal coordinates -/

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

/-- Radial coordinate in the conformal product metric, in the original labels. -/
def altitude (w : ℝ → Ambient n → ℝ) (y : Directions n) (t : ℝ) :=
  Z.height (w t) (P.M t y.val)

theorem conformal_motion (H : R.LongTime a b u s) (A : Path Z R (Ici 0) u w)
    (ht : 0 ≤ t) (y : Directions n) :
    DifferentiableAt ℝ (P.altitude w y) t ∧ 0 ≤ m.orientation * deriv (P.altitude w y) t ∧
    HasDerivAt (fun r => P.M r y.val)
      ((-m.σ * deriv (P.altitude w y) t) • ((toDual ℝ (Ambient n)).symm
        (fderiv ℝ (Z.height (w t)) (P.M t y.val)))) t := by
  let x := P.η t y
  let d := R.residual (data (u t) x.val)
  let v := Z.tilt (w t) x.val
  let θ := Z.θ (w t x.val)
  have he : P.M t y.val = x.val := (P.labels t ht).value y
  have ha := A.regular ht x
  have hθ : 0 < θ := Z.positive _ ha.height
  have hv : 0 < v := ha.pos
  have hd : dt w t x.val = m.σ * (v * d) := by
    unfold v
    rw [A.speed t ht,R.equation _ (A.admissible t ht x),A.tilt_eq ht]
    rfl
  have hγ : HasDerivAt (fun r => P.M r y.val) (Z.angular w t x.val) t := by
    rw [Z.angular_drift]
    exact P.label_velocity A ht y
  have hh : HasDerivAt (fun r => w r (P.M r y.val)) ((m.σ * d) * v⁻¹) t := by
    have hu := (A.smooth t ht x).differentiableAt (by simp)
    have hw : HasFDerivAt w.uncurry (fderiv ℝ w.uncurry (t,x.val)) (t,P.M t y.val) := by
      rw [he]; exact hu.hasFDerivAt
    apply (hw.comp_hasDerivAt (f:=fun r => (r,P.M r y.val)) t
      ((hasDerivAt_id' t).prodMk hγ)).congr_deriv
    have hf := congrArg Prod.fst (ha.cancel hd)
    simp only [Prod.smul_fst,smul_eq_mul] at hf
    change _ = (m.σ * d) * (Z.tilt (w t) x.val)⁻¹
    rw [← hf,has_dx hu,dt,← map_add]
    simp
  have hf : HasDerivAt Z.conformal θ⁻¹ (w t (P.M t y.val)) := by
    rw [he]
    exact (Z.conformal_derivative ha.height).self_of_nhds
  have hder : HasDerivAt (P.altitude w y) (θ⁻¹ * (m.σ * d * v⁻¹)) t := hf.comp t hh
  refine ⟨hder.differentiableAt,?_,?_⟩
  · have hg := ((has_dt ((A.smooth t ht x).differentiableAt (by simp))).const_mul
      m.orientation).hasDerivWithinAt (s:=Ici 0)
    have hm : MonotoneOn (fun r => m.orientation * w r x.val) (Ici 0) := by
      intro r hr t ht hrt
      dsimp only
      rw [A.agrees hr,A.agrees ht]
      exact H.monotone x hr ht hrt
    have ho : 0 ≤ m.orientation * dt w t x.val := by
      rw [← hg.derivWithin (uniqueDiffOn_Ici _ _ ht)]
      exact hm.derivWithin_nonneg
    rw [hder.deriv]
    convert mul_nonneg ho (show 0 ≤ θ⁻¹ * (v⁻¹)^2 by positivity) using 1
    rw [hd]
    field_simp
  have hr : fderiv ℝ (w t) x.val x.val = 0 := by
    rw [A.agrees ht]
    have hi := add_pos_of_nonneg_of_pos ht one_pos
    have hw := H.global _ hi
    have ht' : t ∈ Icc 0 (t+1) := ⟨ht,(lt_add_one _).le⟩
    exact Recovery.radial_zero (fun hr => Recovery.scale_of_radial (hw.radial _ ht') hr)
      (hw.smooth ht') x
  rw [hder.deriv,he,Chord.slope_eq (A.smooth_slice ht) ha.height hr]
  apply hγ.congr_deriv
  have hf := congrArg Prod.snd (ha.cancel hd)
  simp only [Prod.smul_snd,smul_smul] at hf
  rw [hf,smul_smul]
  change ((m.σ * d) * (-m.σ / (v * θ^2))) • _ = (_ * θ⁻¹) • _
  congr 1
  field_simp

end Motion

end ParabolicCurvature.Analysis.Polar
