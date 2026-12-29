import ParabolicCurvature.DualSupportFlow
import ParabolicCurvature.PolarProjective

/-! # The polar equation in projective coordinates -/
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


open DualSupport

variable {w d : ℝ → ℝ} {J : Set ℝ} {Ω : Set (Point n)} {G : Point n → ℝ}

theorem Projective.strict (W : Projective m w d J) (hs : Newton.Smooth s)
    (hz : ∀ x : Directions n, data s x.val ∈ admissible m w d J n) :
    Strict (ratio w d ∘ s) :=
  ⟨fun x => (W.smooth_ratio (hz x).1.2.1).comp x.val (hs x),
    fun x => ratio_strict W hs (hz x)⟩

theorem Projective.flow (W : Projective m w d J) (hΩ : R.Ω = admissible m w d J n)
    (hT : 0 < T) (H : Flow R.G R.Ω (Icc 0 T) u)
    (he : ∀ t ∈ Icc 0 T, ∀ x : Directions n,
      let h := ratio w d ∘ u t
      let y := ray h x
      data (dual h) y.val ∈ Ω ∧ G (data (dual h) y.val) =
        dual h y.val / (h x.val * w (u t x.val)^2) * R.v (data (u t) x.val) *
          R.residual (data (u t) x.val)) :
    Flow G Ω (Icc 0 T) (fun t => dual (ratio w d ∘ u t)) := by
  obtain ⟨g,hg,hgu⟩ := H.extension hT R.domain R.smooth
  let L := fun r => ratio w d ∘ g r
  have ha (t) (ht : t ∈ Icc 0 T) (x : Directions n) :
      data (u t) x.val ∈ admissible m w d J n := hΩ ▸ (H.eqn t ht x).1
  have hs : SmoothAlong L (Icc 0 T) := by
    intro t ht x
    have hz : g t x.val ∈ J := by rw [hgu ht]; exact (ha t ht x).1.2.1
    exact (W.smooth_ratio hz).comp (f:=g.uncurry) (t,x.val) (hg t ht x)
  have hj : ∀ t ∈ Icc 0 T, Strict (L t) := by
    intro t ht
    dsimp only [L]
    rw [hgu ht]
    exact W.strict (H.smooth ht) (ha t ht)
  suffices hh : Flow G Ω (Icc 0 T) (fun t => dual (L t)) by
    refine hh.restrict Subset.rfl ?_
    intro t ht
    dsimp only [L]
    rw [hgu ht]
  refine DualSupport.flow hs hj (uniqueDiffOn_Icc hT) ?_
  intro t ht x
  have hr : HasDerivWithinAt (fun r => g r x.val) (R.G (data (u t) x.val)) (Icc 0 T) t :=
    (H.eqn t ht x).2.congr (fun _ hr => congrFun (hgu hr) _) (congrFun (hgu ht) _)
  have hz : g t x.val ∈ J := by rw [hgu ht]; exact (ha t ht x).1.2.1
  have hd := (W.quotient _ hz).comp_hasDerivWithinAt t hr
  have hu := uniqueDiffOn_Icc hT t ht
  have hh := (has_dt ((hs t ht x).differentiableAt (by simp))).hasDerivWithinAt (s:=Icc 0 T)
  have hv : dt L t x.val = -m.σ / w (g t x.val) ^ 2 * R.G (data (u t) x.val) :=
    (hh.derivWithin hu).symm.trans (hd.derivWithin hu)
  have hL : L t = ratio w d ∘ u t := by dsimp only [L]; rw [hgu ht]
  dsimp only
  rw [hv,hgu ht,hL,R.equation _ (H.eqn t ht x).1]
  refine ⟨(he t ht x).1,(he t ht x).2.trans ?_⟩
  unfold RadialEquation.residual
  cases m <;> simp only [CurvedLaw.σ] <;> ring

end ParabolicCurvature.Analysis.Polar
