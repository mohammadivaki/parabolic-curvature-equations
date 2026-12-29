import ParabolicCurvature.PolarSource
import ParabolicCurvature.DatumExtension

/-! # Extending the positive prescribed function to the open set of jets -/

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

variable {z : Point n} {J : Set ℝ} {d : ℝ → ℝ}
    {f : SphericalDatum n} {g : Point n → ℝ}
    {K : Set (Ambient (n+1) × Ambient (n+1))}

/-- Smoothness up to the boundary, expressed by a representative on a
neighborhood of all the allowed positions and normals at positive support. -/
def SmoothRepresentative (K : Set (Ambient (n+1) × Ambient (n+1)))
    (f : SphericalDatum n) : Prop :=
  ∃ (q : SphericalDatum n) (U : Set (Args (Ambient (n+1)))), IsOpen U ∧
    Ioi (0:ℝ) ×ˢ K ⊆ U ∧ ContDiffOn ℝ ∞ q U ∧ EqOn q f (Ioi (0:ℝ) ×ˢ K)

theorem smoothRepresentative_of_open {U : Set (Args (Ambient (n+1)))} (hu : IsOpen U)
    (hi : Ioi (0:ℝ) ×ˢ K ⊆ U) (hf : ContDiffOn ℝ ∞ f U) : SmoothRepresentative K f :=
  ⟨f,U,hu,hi,hf,fun _ _ => rfl⟩

/-- In the logarithmic support variable the set of geometric arguments
is closed, including when the supports approach zero. -/
theorem SmoothRepresentative.extension (H : SmoothRepresentative K f) (hK : IsClosed K)
    (hp : ∀ p ∈ Ioi (0:ℝ) ×ˢ K, 0 < f p) :
    ∃ G : SphericalDatum n, (∀ p, 0 < G p) ∧
      (∀ p, 0 < p.1 → ContDiffAt ℝ ∞ G p) ∧ EqOn G f (Ioi (0:ℝ) ×ˢ K) := by
  obtain ⟨q,U,hu,hi,hq,he⟩ := H
  let L : Args (Ambient (n+1)) → Args (Ambient (n+1)) :=
    fun p => (exp p.1,p.2)
  have hl : ContDiff ℝ ∞ L := (contDiff_exp.comp contDiff_fst).prodMk contDiff_snd
  let D : Set (Args (Ambient (n+1))) := univ ×ˢ K
  have hd : IsClosed D := isClosed_univ.prod hK
  have hm : MapsTo L D (Ioi (0:ℝ) ×ˢ K) := fun p h => ⟨exp_pos _,h.2⟩
  have hv : D ⊆ L ⁻¹' U := fun _ h => hi (hm h)
  have hs : ContDiffOn ℝ ∞ (q ∘ L) (L ⁻¹' U) :=
    hq.comp hl.contDiffOn (fun _ h => h)
  have hpos (p) (h : p ∈ D) : 0 < (q ∘ L) p := by
    rw [Function.comp_apply,he (hm h)]
    exact hp _ (hm h)
  obtain ⟨g,hg,hg',hg'',_⟩ :=
    positive_reciprocal_extension hd (hu.preimage hl.continuous) hv hs hpos
  let T : Args (Ambient (n+1)) → Args (Ambient (n+1)) := fun p => (log p.1,p.2)
  refine ⟨fun p => (g (T p))⁻¹,fun p => inv_pos.mpr (hg' _),fun p h => ?_,fun p h => ?_⟩
  · have ht : ContDiffAt ℝ ∞ T p :=
      (contDiffAt_fst.log h.ne').prodMk contDiffAt_snd
    exact (hg.contDiffAt.comp p ht).inv (hg' _).ne'
  · have ht : T p ∈ D := ⟨mem_univ _,h.2⟩
    have hl' : L (T p) = p := by simp [L,T,exp_log (show 0 < p.1 from h.1)]
    dsimp only
    rw [(hg'' _ ht).eq_of_nhds,Pi.inv_apply,Function.comp_apply,inv_inv,hl',he h]

theorem Quadric.source (Q : Quadric Z) (W : Warping Z.θ d J)
    (hs : SmoothRepresentative K f) (hK : IsClosed K)
    (hp : ∀ p ∈ Ioi (0:ℝ) ×ˢ K, 0 < f p)
    (he : ∀ z ∈ base m Z.θ J n, ‖z.1.1‖ = 1 → z.1.2.1 ∈ Icc a b →
      (Z.jetArgs z).2 ∈ K) : ∃ g, SourceRealization Z J f g := by
  obtain ⟨G,hg,hg',hfg⟩ := hs.extension hK hp
  refine ⟨G ∘ Z.jetArgs,⟨fun _ _ => hg _,fun z hz => ?_,fun _ _ _ _ _ => rfl⟩,?_⟩
  · exact (hg' _ (Geometry.jetArgs_pos W hz)).comp z (Q.jetArgs_smooth W hz)
  intro z hz hu hr
  exact hfg (show Z.jetArgs z ∈ Ioi (0:ℝ) ×ˢ K from
    ⟨Geometry.jetArgs_pos W hz,he _ hz hu hr⟩)

end ParabolicCurvature.Analysis.Polar
