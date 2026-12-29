import ParabolicCurvature.CurvedVelocity

/-! # The purely normal motion of a radial graph

The labels and the embeddings are smooth up to the initial time.
The label maps are bijective, and the immersed images are exactly
the radial graphs, with their oriented spacelike geometry.
-/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis

open LabelFlow Continuation Space

variable {n : ℕ} {a b T t : ℝ} {F : (Fin n → ℝ) → ℝ}
    {u : ℝ → Ambient n → ℝ} {s : Ambient n → ℝ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

namespace Polar

open InnerProductSpace

variable {m : CurvedLaw} {I : Set ℝ} {w : ℝ → Ambient n → ℝ}
    {R : RadialEquation F m} {x : Directions n} {v : ℝ}


variable {Z : Geometry n m a b}

structure Slice (Z : Geometry n m a b) (s : Ambient n → ℝ)
    (η : Directions n → Directions n) (X N : Ambient n → Ambient (n+1)) : Prop where
  position : ∀ y : Directions n, X y.val = Z.graph s (η y).val
  normal : ∀ y : Directions n, N y.val = Z.normal s (η y).val
  image : range (fun y : Directions n => X y.val) =
    range (fun y : Directions n => Z.graph s y.val)
  embedded : IsClosedEmbedding (fun y : Directions n => X y.val)
  immersed : ∀ y : Directions n, InjOn (fderiv ℝ X y.val) (Tangent y : Set (Ambient n))
  spacelike : ∀ y : Directions n, ∀ k ∈ Tangent y, k ≠ 0 →
    0 < Z.metric (fderiv ℝ X y.val k) (fderiv ℝ X y.val k)
  unit : ∀ y : Directions n, Z.metric (N y.val) (N y.val) = m.σ
  oriented : ∀ y : Directions n, 0 <
    m.σ * Z.metric (N y.val) (Z.radial (s (η y).val) (η y).val)
  orthogonal : ∀ y : Directions n, ∀ k ∈ Tangent y,
    Z.metric (N y.val) (fderiv ℝ X y.val k) = 0

theorem slice {M : Ambient n → Ambient n} {η : Directions n → Directions n}
    (h : ∀ x : Directions n, Z.At s x) (L : Labels M η) :
    Slice Z s η (Z.graph s ∘ M) (Z.normal s ∘ M) := by
  have hc (y : Directions n) : ContDiffAt ℝ ∞ (Z.graph s) (M y.val) := by
    rw [L.value]
    exact (h _).smooth_graph
  have hd (y : Directions n) (k : Ambient n) :
      fderiv ℝ (Z.graph s ∘ M) y.val k =
        fderiv ℝ (Z.graph s) (η y).val (fderiv ℝ M y.val k) := by
    rw [fderiv_comp _ ((hc y).differentiableAt (by simp))
      ((L.smooth y).differentiableAt (by simp)),L.value]
    rfl
  have hp (y : Directions n) : (Z.graph s ∘ M) y.val = Z.graph s (η y).val := by
    rw [Function.comp_apply,L.value]
  have hn (y : Directions n) : (Z.normal s ∘ M) y.val = Z.normal s (η y).val := by
    rw [Function.comp_apply,L.value]
  refine ⟨hp,hn,?_,?_,?_,?_,?_,?_,?_⟩
  · ext z
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨η y,(hp y).symm⟩
    rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := L.bijective.2 y
    exact ⟨x,hp x⟩
  · have hh : Continuous (fun y : Directions n => (Z.graph s ∘ M) y.val) :=
      continuous_iff_continuousAt.mpr fun y => ((hc y).comp y.val (L.smooth y)).continuousAt.comp
        continuous_subtypeVal.continuousAt
    refine hh.isClosedEmbedding ?_
    intro x y he
    change (Z.graph s ∘ M) x.val = (Z.graph s ∘ M) y.val at he
    rw [hp,hp] at he
    exact L.bijective.1 (Z.injective _ (h (η x)).height _ (h (η y)).height _ _ he)
  · intro y k hk l hl he
    rw [hd,hd] at he
    exact L.injective y hk hl ((h _).injective (L.tangent y _ hk) (L.tangent y _ hl) he)
  · intro y k hk hne
    rw [hd]
    apply (h _).positive (L.tangent y _ hk)
    exact fun he => hne (L.injective y hk (Tangent y).zero_mem (he.trans (map_zero _).symm))
  · intro y
    rw [hn]
    exact (h _).unit
  · intro y
    rw [hn,(h (η y)).oriented]
    exact inv_pos.mpr (h _).pos
  intro y k hk
  rw [hn,hd]
  exact (h _).orthogonal (L.tangent y _ hk)

structure Motion (Z : Geometry n m a b) (R : RadialEquation F m) (I : Set ℝ)
    (u : ℝ → Ambient n → ℝ) where
  M : ℝ → Ambient n → Ambient n
  η : ℝ → Directions n → Directions n
  X : ℝ → Ambient n → Ambient (n+1)
  N : ℝ → Ambient n → Ambient (n+1)
  initial : ∀ y, η 0 y = y
  labels : ∀ t ∈ I, Labels (M t) (η t)
  smooth_labels : ∀ t ∈ I, ∀ y : Directions n, ContDiffAt ℝ ∞ M.uncurry (t,y.val)
  smooth : ∀ t ∈ I, ∀ y : Directions n, ContDiffAt ℝ ∞ X.uncurry (t,y.val)
  smooth_normal : ∀ t ∈ I, ∀ y : Directions n, ContDiffAt ℝ ∞ N.uncurry (t,y.val)
  geometry : ∀ t ∈ I, Slice Z (u t) (η t) (X t) (N t)
  velocity : ∀ t ∈ I, ∀ y : Directions n, HasDerivAt (fun r => X r y.val)
    ((m.σ * R.residual (data (u t) (η t y).val)) • N t y.val) t

theorem Path.motion (H : Path Z R I u w) (P : MovingLabels I (Z.angular w)) :
    Nonempty (Motion Z R I u) := by
  let X := fun r => Z.graph (w r) ∘ P.M r
  let N := fun r => Z.normal (w r) ∘ P.M r
  refine ⟨⟨P.M,P.ν,X,N,P.start,P.labels,P.smooth,?_,?_,?_,?_⟩⟩
  · intro t ht y
    let J := fun p : ℝ × Ambient n => (w.uncurry p,p.2)
    have hc : ContDiffAt ℝ ∞ (Z.chart ∘ J) (t,P.M t y.val) := by
      rw [(P.labels t ht).value]
      exact (Z.smooth _ (H.regular ht _).height _).comp (f:=J) _
        ((H.smooth _ ht _).prodMk contDiffAt_snd)
    exact hc.comp (f:=fun a : ℝ × Ambient n => (a.1,P.M.uncurry a))
      (t,y.val) (contDiffAt_fst.prodMk (P.smooth t ht y))
  · intro t ht y
    have hc : ContDiffAt ℝ ∞ (fun p : ℝ × Ambient n => Z.normal (w p.1) p.2)
        (t,P.M t y.val) := by
      rw [(P.labels t ht).value]
      exact (H.regular ht _).smooth_normal (H.smooth _ ht _)
    exact hc.comp (f:=fun a : ℝ × Ambient n => (a.1,P.M.uncurry a))
      (t,y.val) (contDiffAt_fst.prodMk (P.smooth t ht y))
  · intro t ht
    rw [← H.agrees ht]
    exact slice (H.regular ht) (P.labels t ht)
  intro t ht y
  have h := H.along ht (γ:=fun r => P.M r y.val) ((P.labels t ht).value y) (P.equation t ht y)
  unfold N
  rw [Function.comp_apply,(P.labels t ht).value]
  exact h

theorem finite_motion (A : Flow R.G R.Ω (Icc 0 T) u) (hT : 0 < T)
    (ht : Z.Tilt R) (hr : ∀ t ∈ Icc 0 T, ∀ x : Directions n, u t x.val ∈ Icc a b) :
    Nonempty (Motion Z R (Icc 0 T) u) := by
  obtain ⟨w,hw,he⟩ := A.extension hT R.domain R.smooth
  have H : Path Z R (Icc 0 T) u w := ⟨hw,he,hr,
    fun t hs x => (A.eqn t hs x).1,ht,A.extension_speed hT he hw⟩
  obtain ⟨P⟩ := H.tangent.finite
  exact H.motion P

theorem global_motion (A : Global R.G R.Ω u) (ht : Z.Tilt R)
    (hr : ∀ t ∈ Ici 0, ∀ x : Directions n, u t x.val ∈ Icc a b) :
    Nonempty (Motion Z R (Ici 0) u) := by
  obtain ⟨w,hw,he⟩ := A.extension R.domain R.smooth
  have H : Path Z R (Ici 0) u w := by
    refine ⟨hw,he,hr,fun _ hs => RadialEquation.data_mem A hs,ht,?_⟩
    intro t hs
    have hT : 0 < t+1 := add_pos_of_nonneg_of_pos hs one_pos
    exact (A _ hT).extension_speed hT (he.mono Icc_subset_Ici_self)
      (fun r hr => hw r hr.1) t ⟨hs,(lt_add_one _).le⟩
  obtain ⟨P⟩ := H.tangent.infinite
  exact H.motion P

theorem motion (H : R.LongTime a b u s) (ht : Z.Tilt R) :
    Nonempty (Motion Z R (Ici 0) u) :=
  global_motion H.global ht H.height

theorem initial (H : R.LongTime a b u s) (P : Motion Z R (Ici 0) u) (x : Directions n) :
    P.X 0 x.val = Z.chart (m.initial a b,x.val) := by
  rw [(P.geometry _ (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)).position,P.initial,H.initial]
  rfl

theorem limit_slice (H : R.LongTime a b u s) (ht : Z.Tilt R) :
    Slice Z s id (Z.graph s ∘ fun x => (directionOf x).val)
      (Z.normal s ∘ fun x => (directionOf x).val) := by
  refine slice (fun x => ?_) (radial_labels n)
  have f := H.stationary
  refine ⟨f.height x,f.smooth x,?_⟩
  rw [ht s f.smooth x (f.admissible x) (f.height x)]
  exact mul_pos (pow_pos (Z.positive _ (f.height x)) _) (pow_pos (R.tilt _ (f.admissible x)) _)

end Polar

end ParabolicCurvature.Analysis
