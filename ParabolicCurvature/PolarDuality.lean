import ParabolicCurvature.PolarRecovery
import ParabolicCurvature.PolarRatioInverse
import ParabolicCurvature.PolarDualData
import ParabolicCurvature.DualSupportProjective

/-! # Duality for the reciprocal equation in projective coordinates -/

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis.Polar

open InnerProductSpace Real RoundSphere ParabolicCurvature.Evolution

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

variable {n : ℕ} {a b : ℝ} {m : CurvedLaw} {s : Ambient n → ℝ}
    {x : Directions n} {Z : Geometry n m a b} {h k : Ambient n}

open LabelFlow Continuation Space DualSupport

variable {ℓ L : ℝ} {w d : ℝ → ℝ} {J : Set ℝ}
    {F : (Fin n → ℝ) → ℝ} {f G : Point n → ℝ} {Ω : Set (Point n)}

theorem dual_speed_at_ray (hF : Assumption31i F) (W : Projective m w d J)
    (H : RadialSource m w J f) (hm : m.law = .reciprocal) (hi : Icc a b ⊆ J)
    (hG : ∀ (p : JetParameters m w n a b ℓ L) (κ : Fin n → ℝ), κ ∈ gammaPlus n →
      JetParameters.dual d (p,κ) ∈ Ω ∧ G (JetParameters.dual d (p,κ)) =
        p.dualHeight d / (p.supportHeight d * w p.height ^ 2) * p.angle *
          ((F κ)⁻¹ - (f ((p.direction.val,p.height,0),p.gradient))⁻¹))
    (hs : Newton.Smooth s)
    (hr : ∀ x : Directions n, s x.val ∈ Icc a b)
    (hz : ∀ x : Directions n, data s x.val ∈ admissible m w d J n)
    (hv : ∀ x : Directions n, tilt m w (data s x.val) ∈ Icc ℓ L)
    (x : Directions n) :
    let R := radial hF W.toWarping H
    let h := ratio w d ∘ s
    let y := ray h x
    data (dual h) y.val ∈ Ω ∧ G (data (dual h) y.val) =
      dual h y.val / (h x.val * w (s x.val)^2) * R.v (data s x.val) *
        R.residual (data s x.val) := by
  obtain ⟨p,hx,hr',ht,hp,he,_⟩ := data_parameters W.toWarping hs (hr x) (hz x) (hv x)
  have hκ := (eigen_frame (hz x).2).1
  have hd := p.dual_ratio W hi hs hz hx hr' ht hp he hκ
  have hy := p.dualHeight_value W hs (hz x) (W.strict hs hz) hx hr' hp
  have hf : f ((x.val,s x.val,0),(data s x.val).2) = f (data s x.val) :=
    H.constant _ _ _ _ (data s x.val).1.2.2
  have hg := hG p _ hκ
  rw [hd,← hy,JetParameters.supportHeight,hr',ht,hx,hp,hf] at hg
  dsimp only [RadialEquation.residual]
  rw [hm]
  exact hg

theorem radial_duality (hF : Assumption31i F) (W : Projective m w d J)
    (H : RadialSource m w J f) (hm : m.law = .reciprocal) (hi : Icc a b ⊆ J)
    (hℓ : 0 < ℓ)
    (hbound : ∀ s : Ambient n → ℝ, Newton.Smooth s →
      (∀ x : Directions n, s x.val ∈ Icc a b) →
      (∀ x : Directions n, data s x.val ∈ admissible m w d J n) →
      ∀ x : Directions n, tilt m w (data s x.val) ∈ Icc ℓ L)
    (ho : IsOpen Ω) (hs : ContDiffOn ℝ ∞ G Ω) (hp : Parabolic G Ω) (hc : Concave G Ω)
    (hG : ∀ (p : JetParameters m w n a b ℓ L) (κ : Fin n → ℝ), κ ∈ gammaPlus n →
      JetParameters.dual d (p,κ) ∈ Ω ∧ G (JetParameters.dual d (p,κ)) =
        p.dualHeight d / (p.supportHeight d * w p.height ^ 2) * p.angle *
          ((F κ)⁻¹ - (f ((p.direction.val,p.height,0),p.gradient))⁻¹)) :
    Nonempty ((radial hF W.toWarping H).Duality a b (Recovery.Parameters m w n a b ℓ L)) := by
  obtain ⟨χ,hχ⟩ := W.inverse
  obtain ⟨R,hR,he⟩ := Recovery.recover_jets (n:=n) (L:=L) W hi hℓ (χ:=χ)
    (fun r hr => hχ r (hi hr))
  let q : Recovery.Parameters m w n a b ℓ L × (Fin n → ℝ) →
      JetParameters m w n a b ℓ L × (Fin n → ℝ) := fun z => (z.1.1,z.2)
  have hq : Continuous q := (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have hmq : MapsTo q (univ ×ˢ gammaPlus n) (univ ×ˢ gammaPlus n) :=
    fun z hz => ⟨mem_univ _,hz.2⟩
  refine ⟨{
    domain := Ω
    speed := G
    openDomain := ho
    smooth := hs
    elliptic := hp
    concave := hc
    primal := JetParameters.primal d ∘ q
    dual := JetParameters.dual d ∘ q
    contPrimal := ((JetParameters.continuous_primal W.toWarping hi hℓ).comp hq).continuousOn
    contDual := (JetParameters.continuous_dual W.toWarping hi hℓ).comp hq.continuousOn hmq
    primalMem := fun z hz => z.1.1.primal_mem z.2 W.toWarping hi hℓ hz.2
    dualMem := fun z hz => (hG z.1.1 z.2 hz.2).1
    U := Recovery.band n
    openU := Recovery.band_open n
    contains := Recovery.band_contains n
    avoids := Recovery.band_avoids n
    recover := R
    continuous := hR
    coordinates := ?_
  }⟩
  intro T hT u hu hr
  have hz (t) (ht : t ∈ Icc 0 T) (x : Directions n) :
      data (u t) x.val ∈ admissible m w d J n := (hu.2.eqn t ht x).1
  have hv (t) (ht : t ∈ Icc 0 T) := hbound (u t) (hu.2.smooth ht) (hr t ht) (hz t ht)
  let c : Icc (1/2:ℝ) 2 := ⟨1,by norm_num⟩
  refine ⟨fun t => dual (ratio w d ∘ u t),?_,?_,?_,?_⟩
  · exact W.flow (R:=radial hF W.toWarping H) rfl hT hu.2 (fun t ht =>
      dual_speed_at_ray hF W H hm hi hG (hu.2.smooth ht) (hr t ht) (hz t ht) (hv t ht))
  · intro t ht x
    have ht' := Ico_subset_Icc_self ht
    obtain ⟨p,_,_,_,_,_,hpr⟩ := data_parameters W.toWarping (hu.2.smooth ht') (hr t ht' x)
      (hz t ht' x) (hv t ht' x)
    exact ⟨(p,c),hpr⟩
  · intro t ht y
    have ht' := Ico_subset_Icc_self ht
    obtain ⟨p,x,hd⟩ := JetParameters.dual_coordinates W hi (hu.2.smooth ht') (hr t ht')
      (hz t ht') (hv t ht') y
    exact ⟨(p,c),x,hd⟩
  · intro t ht
    have ht' := Ico_subset_Icc_self ht
    exact he (u t) (hu.2.radial t ht') (hu.2.spatial t ht') (hr t ht')
      (W.strict (hu.2.smooth ht') (hz t ht')) (hz t ht') (hv t ht')

end ParabolicCurvature.Analysis.Polar
