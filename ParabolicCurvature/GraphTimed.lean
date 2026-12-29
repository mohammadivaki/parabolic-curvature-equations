import ParabolicCurvature.GraphLaw

/-! # The time coordinate and the coefficients of Lemma 4.1 on a Euclidean slab -/
noncomputable section

open Set Filter Topology
open scoped ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis
open ParabolicCurvature.Evolution

variable {n : ℕ} {t : ℝ} {F : (Fin n → ℝ) → ℝ} {φ : PrescribedData n}
    {G : Point n → ℝ} {x : Directions n} {u : ℝ → Ambient n → ℝ} {Φ : ℝ → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 850000

private theorem D_time (v : PatchSpace n) :
    D v (Prod.fst : PatchSpace n → ℝ) = fun _ => v.1 := by
  funext y
  rw [D,fderiv_fst]
  rfl

def GraphPatch.clock (P : GraphPatch G u t x) (B : WeakLimit.Support (Ambient n) n) :
    Clock (P.chart B) where
  time := Prod.fst
  smooth := contDiff_fst.contDiffAt
  dt := by rw [D_time]; rfl
  ds i := by rw [D_time]; rfl
  dds i := by rw [D_time,D_const]

/-- The order zero coefficient is independent of the choice of principal
frame. The ordered principal curvatures depend continuously on the point. -/
theorem slab_speed_continuous (S : MotionCharts n t F) (hF : Assumption31i F)
    (flat : ∀ x, (S.chart x).K = 0) (riem : ∀ x, (S.chart x).σ = 1)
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
    rw [Slab.speedValue,velocity,Curvature.speed,Datum.value,Function.comp_apply,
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
  simp only [potential,Datum.orderZero,flat,riem,zero_mul,one_mul,sub_zero,add_zero]
  exact (hp.mul hs).add (hx.add (hz.mul S.radial_cont))

end ParabolicCurvature.Analysis
