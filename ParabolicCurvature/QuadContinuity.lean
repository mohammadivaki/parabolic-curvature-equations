import ParabolicCurvature.QuadLaw

/-! # Continuity of the geometric coefficients in the radial labels -/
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

open RadialEquation

theorem Motion.continuous_args (H : Motion Z R (Icc 0 T) u) (Q : Model Z) (ht : t ≤ T) :
    Continuous (fun z : Cylinder n t => Q.args (u z.1) z.2) := by
  let f := fun z : Cylinder n t => (z.1,H.η z.1 z.2)
  have hh (z : Cylinder n t) : (z.1:ℝ) ∈ Icc 0 T := ⟨z.1.prop.1,z.1.prop.2.trans ht⟩
  have hc {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {Y : ℝ → Ambient n → V}
      (hy : ∀ t ∈ Icc 0 T, ∀ y : Directions n, ContDiffAt ℝ ∞ Y.uncurry (t,y.val)) :
      Continuous (fun z : Cylinder n t => Y z.1 z.2.val) := by
    have hc' : Continuous (fun z : Cylinder n t => ((z.1 : ℝ),z.2.val)) := by fun_prop
    exact continuous_iff_continuousAt.mpr fun z =>
      (hy _ (hh z) z.2).continuousAt.comp (f:=fun z : Cylinder n t => ((z.1 : ℝ),z.2.val))
        hc'.continuousAt
  have hf : Continuous f := by
    refine continuous_fst.prodMk (continuous_induced_rng.mpr ?_)
    apply (hc H.smooth_labels).congr
    intro z
    exact (H.labels _ (hh z)).value _
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨y,hy⟩ := (H.labels _ (hh z)).bijective.2 z.2
    exact ⟨(z.1,y),Prod.ext rfl hy⟩
  rw [(hf.isClosedMap.isQuotientMap hf hs).continuous_iff]
  have hN := hc H.smooth_normal
  have hX := hc H.smooth
  have hA : Continuous (fun z : Cylinder n t => axial (H.N z.1 z.2.val)) :=
    continuous_const.inner hN
  refine (((continuous_const (y:=Q.μ)).mul hA).neg.prodMk (hX.prodMk hN)).congr ?_
  intro z
  simp only [Function.comp_apply,Pi.neg_apply,Pi.mul_apply,f,Model.args,(H.geometry _ (hh z)).position,
    (H.geometry _ (hh z)).normal]

variable {σ K : ℝ} {φ : Args (Ambient (n+1)) → ℝ} {Φ : ℝ → ℝ}

/-- The order zero coefficient is independent of the choice of principal
frame. The ordered principal curvatures depend continuously on the point. -/
theorem quad_speed_continuous (S : SliceSlab F (FrameSpace n) t) (hF : Assumption31i F)
    (curv : ∀ x, (S.chart x).K = K) (sig : ∀ x, (S.chart x).σ = σ)
    (hf : ∀ x, (S.datum x).φ = φ) (ho : ∀ x, (S.speed x).Φ = Φ)
    (ha : Continuous (fun x => args (S.radial x) (S.chart x).z)) :
    Continuous S.speedValue ∧ Continuous (fun x => potential (S.datum x) (S.speed x)) := by
  let A (x) := args (S.radial x) (S.chart x).z
  have hφ (x) : ContDiffAt ℝ ∞ φ (A x) := by
    rw [← hf x]
    exact (S.datum x).smooth
  have hΦ (x) : ContDiffAt ℝ ∞ Φ (F (S.κ x)) := by
    rw [← ho x,← S.value x]
    exact (S.speed x).outer
  have hc : Continuous (fun x => F (S.κ x)) := continuous_iff_continuousAt.mpr fun x =>
    (hF.smooth _ (S.convex x)).continuousAt.comp (f:=S.κ) S.continuous.continuousAt
  have hg : Continuous (fun x => φ (A x)) := continuous_iff_continuousAt.mpr fun x =>
    (hφ x).continuousAt.comp (f:=A) ha.continuousAt
  have hG : Continuous (fun x => Φ (F (S.κ x))) := continuous_iff_continuousAt.mpr fun x =>
    (hΦ x).continuousAt.comp (f:=fun y => F (S.κ y)) hc.continuousAt
  constructor
  · apply (hg.sub hG).congr
    intro x
    rw [Slab.speedValue,Evolution.velocity,Curvature.speed,Datum.value,Function.comp_apply,
      Function.comp_apply,hf,ho,S.value]
    rfl
  have hd : Continuous (fun x => fderiv ℝ φ (A x)) :=
    continuous_iff_continuousAt.mpr fun x =>
      ((hφ x).continuousAt_fderiv (by simp)).comp (f:=A) ha.continuousAt
  have hp : Continuous (fun x => (S.speed x).prime) := by
    simp only [Curvature.prime,D,ho,S.value]
    exact continuous_iff_continuousAt.mpr fun x =>
      (((hΦ x).continuousAt_fderiv (by simp)).comp (f:=fun y => F (S.κ y)) hc.continuousAt).clm_apply continuousAt_const
  have hw (i) : Continuous (fun x => (S.speed x).w i) := by
    have e (x) := (S.speed x).spectral_weight (S.frame x) (S.spectral x) hF (S.convex x) i
    simp only [e,partialCurvature]
    exact continuous_iff_continuousAt.mpr fun x =>
      (((hF.smooth _ (S.convex x)).continuousAt_fderiv (by simp)).comp (f:=S.κ)
        S.continuous.continuousAt).clm_apply continuousAt_const
  have hs : Continuous (fun x => (S.speed x).square) :=
    continuous_finsetSum _ fun i _ =>
      (hw i).mul (((continuous_apply i).comp S.continuous).pow 2)
  have hn : Continuous (fun x => (S.chart x).N (S.chart x).z) := ha.snd.snd
  have hx : Continuous (fun x => (S.datum x).dx ((S.chart x).N (S.chart x).z)) := by
    simp only [Datum.dx,hf]
    exact hd.clm_apply (continuous_const.prodMk (hn.prodMk continuous_const))
  have hz : Continuous (fun x => (S.datum x).ds) := by
    simp only [Datum.ds,D,hf]
    exact hd.clm_apply continuous_const
  have hX : Continuous (fun x => (S.chart x).X (S.chart x).z) := ha.snd.fst
  have hν : Continuous (fun x => (S.datum x).dn ((S.chart x).X (S.chart x).z)) := by
    simp only [Datum.dn,hf]
    exact hd.clm_apply (continuous_const.prodMk (continuous_const.prodMk hX))
  have htr : Continuous (fun x => (S.speed x).tr) :=
    continuous_finsetSum _ fun i _ => hw i
  simp only [potential,Datum.orderZero,curv,sig]
  exact (((continuous_const.mul hp).mul hs).add ((continuous_const.mul hp).mul htr)).add
    (((continuous_const.mul hx).add ((continuous_const.mul hz).mul S.radial_cont)).sub
      (continuous_const.mul hν))

end ParabolicCurvature.Analysis.Polar
