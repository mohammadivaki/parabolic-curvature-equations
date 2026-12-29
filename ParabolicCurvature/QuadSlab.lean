import ParabolicCurvature.QuadContinuity
import ParabolicCurvature.QuadOverlap

/-! # The finite strictly convex motion in polar and principal coordinates -/
noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis.Polar

open LabelFlow Continuation Space
open ParabolicCurvature.Evolution

variable {n : ℕ} {a b T t : ℝ} {F : (Fin n → ℝ) → ℝ}
    {u : ℝ → Ambient n → ℝ} {s : Ambient n → ℝ}
    {m : CurvedLaw} {R : RadialEquation F m} {Z : Geometry n m a b}
    {x : Directions n}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

open RadialEquation RoundSphere

variable {Q : Model Z} {φ : Args (Ambient (n+1)) → ℝ}

/-- The values at the centers, together with the scalar quantities
which must agree on chart overlaps. -/
structure Centers (Q : Model Z) (R : RadialEquation F m) (φ : Args (Ambient (n+1)) → ℝ)
    (u : ℝ → Ambient n → ℝ) (S : SliceSlab F (FrameSpace n) t) : Prop where
  start : ∀ z ∈ S.initial, (z.1:ℝ) = 0
  regular : ∀ z : Cylinder n t, LocalData Z R (u z.1) z.2
  K : ∀ z, (S.chart z).K = Q.K
  signature : ∀ z, (S.chart z).σ = m.σ
  metric : ∀ z v w, (S.chart z).B v w = quad Q.μ v w
  north : ∀ z, (S.radial z).pole = (pole n).val
  origin : ∀ z, (S.radial z).b = (-m.σ) • (S.radial z).pole
  position : ∀ z, (S.chart z).X (S.chart z).z = Z.graph (u z.1) z.2.val
  normal : ∀ z, (S.chart z).N (S.chart z).z = Z.normal (u z.1) z.2.val
  support : ∀ z, S.support z = (Q.args (u z.1) z.2).1
  continuous : Continuous S.support
  compatible : ∀ z ∉ S.initial, (S.chart z).InPast fun y =>
    (S.radial z).s y = S.support (S.patch z y)
  formula : ∀ z, (S.datum z).φ = φ
  outer : ∀ z, (S.speed z).Φ = Polar.outer m
  principal : ∀ z, S.κ z = R.curvature u z.1 z.2

theorem Model.frames (Q : Model Z) (hF : Assumption31i F)
    (htilt : Z.Tilt R) (hκ : Z.Principal R) (hc : ContinuousOn R.κ R.Ω)
    (h : ChartData Q R φ)
    {rule : ∀ t, SliceSlab F (FrameSpace n) t → Prop}
    (join : ∀ {t u}, u 0 = (fun _ => m.initial a b) → ∀ S : SliceSlab F (FrameSpace n) t,
      Centers Q R φ u S → rule t S) : Frames Z R (FrameSpace n) rule := by
  intro T _ u hfin hr H t ht
  obtain ⟨g,hg⟩ := hF.spectral
  have hi (z : Cylinder n t) : (z.1:ℝ) ∈ Ico 0 T := ⟨z.1.prop.1,z.1.prop.2.trans_lt ht.2⟩
  let P (z : Cylinder n t) := (H.patch Q hfin.2 hr htilt hκ (hi z) z.2).some
  let initial : Set (Cylinder n t) := {z | (z.1:ℝ) = 0}
  have hp (z : Cylinder n t) (hz : z ∉ initial) : 0 < (z.1:ℝ) :=
    lt_of_le_of_ne z.1.prop.1 (Ne.symm (show (z.1:ℝ) ≠ 0 from hz))
  have A : Flow R.G R.Ω (Icc 0 t) u :=
    hfin.2.restrict (Icc_subset_Icc_right ht.2.le) (fun _ _ => rfl)
  have hc' : Continuous (fun z : Cylinder n t => R.curvature u z.1 z.2) :=
    hc.comp_continuous A.dataContinuous (fun z => (A.eqn _ z.1.prop z.2).1)
  have ha := H.continuous_args Q ht.2.le
  have HH := Patch.overlap hF htilt hκ hg h P
  let S : SliceSlab F (FrameSpace n) t := {
    chart := fun z => (P z).chart
    radial := fun z => (P z).radial
    datum := fun z => (P z).datum h
    speed := fun z => (P z).curvature hF htilt hκ hg
    inv := fun z => (P z).inv
    frame := fun z => (P z).frame htilt hκ
    initial := initial
    motion := fun z hz => (P z).motion_law hF htilt hκ hg h (hp z hz)
    inverse := fun z => (P z).inverse htilt
    spectral := fun _ => hg.mixed_spectral
    convex := fun z => (P z).convex
    continuous := hc'
    radial_cont := by
      have hh : Continuous (fun z : Cylinder n t =>
          Q.μ * Q.B (Z.graph (u z.1) z.2.val) (pole n).val) :=
        continuous_const.mul ((Q.B.continuous.comp ha.snd.fst).clm_apply continuous_const)
      refine hh.congr fun z => ?_
      change _ = (P z).radial.theta (z.1,0)
      rw [(P z).theta,(P z).position]
    patch := fun z => Patch.next z (P z)
    compatible := by
      intro z hz
      have hu := HH z (hp z hz)
      exact ⟨hu.1.mono fun _ hy => ⟨hy.trace,hy.theta,hy.ratio⟩,
        fun i => (hu.2 i).mono fun _ hy => ⟨hy.trace,hy.theta,hy.ratio⟩⟩
  }
  have harg : Continuous (fun z => Evolution.args (S.radial z) (S.chart z).z) :=
    ha.congr fun z => (P z).args_center.symm
  have he : Centers Q R φ u S := by
    refine ⟨fun _ h => h,fun z => (P z).center_data,fun _ => rfl,fun _ => rfl,
      fun _ _ _ => rfl,fun _ => rfl,fun _ => rfl,fun z => (P z).position,
      fun z => (P z).normal,fun z => congrArg Prod.fst (P z).args_center,harg.fst,?_,
      fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
    intro z hz
    have hu := HH z (hp z hz)
    exact ⟨hu.1.mono fun _ hy => hy.support,fun i => (hu.2 i).mono fun _ hy => hy.support⟩
  obtain ⟨hv,hp'⟩ := quad_speed_continuous S hF he.K he.signature he.formula he.outer harg
  refine ⟨S,join hfin.1 S he,⟨fun z => (P z).clock,fun z => z.1,
    continuous_subtypeVal.comp continuous_fst,fun _ => rfl,hv,hp',?_⟩,?_⟩
  · intro z hz
    have hu := HH z (hp z hz)
    exact ⟨hu.1.mono fun _ hy => ⟨hy.time,hy.speed⟩,
      fun i => (hu.2 i).mono fun _ hy => ⟨hy.time,hy.speed⟩⟩
  intro z
  refine ⟨he.principal z,?_⟩
  change φ (Evolution.args (P z).radial (P z).chart.z) = _
  rw [(P z).args_center]
  exact (h _ _ (he.regular z)).2


end ParabolicCurvature.Analysis.Polar
