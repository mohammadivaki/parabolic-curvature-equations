import ParabolicCurvature.PolarSourceCoordinates
import ParabolicCurvature.LabelsExtension
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-! # Smooth extension across the two ends of the axial interval -/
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

open Real RoundSphere TauCeti.HalfSpaceExtension

namespace Strip


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} {f : ℝ × E → ℝ} {p : ℝ × E}

theorem reflected (ho : IsOpen U)
    (hf : ∀ q : ℝ × E, 0 ≤ q.1 → q.2 ∈ U → ContDiffAt ℝ ∞ f q)
    (hp : p.2 ∈ U) : ContDiffAt ℝ ∞ (seeleyExtension f) p := by
  obtain ⟨ψ,hψ,_,h₁,_,hs⟩ := isCompact_singleton.exists_contDiff_cutoff_eventuallyEq_one
    ho (singleton_subset_iff.mpr hp)
  let g := fun q : ℝ × E => ψ q.2 * f q
  have hg : ContDiffOn ℝ ∞ g (upperHalfSpace E) := by
    intro q hq
    apply ContDiffAt.contDiffWithinAt
    by_cases h : q.2 ∈ tsupport ψ
    · exact (hψ.comp contDiff_snd).contDiffAt.mul (hf q (mem_upperHalfSpace.mp hq) (hs h))
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(continuous_snd.tendsto q).eventually
      (notMem_tsupport_iff_eventuallyEq.mp h)] with z hz
    change ψ z.2 = 0 at hz
    simp [g,hz]
  have hr : ContDiff ℝ ∞ (seeleyExtension g) := contDiff_seeleyExtension (n:=⊤) hg
  apply hr.contDiffAt.congr_of_eventuallyEq
  filter_upwards [(continuous_snd.tendsto p).eventually (h₁ p.2 (mem_singleton _))] with z hz
  change ψ z.2 = 1 at hz
  rcases le_or_gt 0 z.1 with h|h
  · simp only [seeleyExtension_of_nonneg _ h,g,hz,one_mul]
  · simp only [seeleyExtension_of_neg _ h,g,timeScale_apply,hz,one_mul]

theorem left (hab : a < b) (ho : IsOpen U)
    (hf : ∀ q : ℝ × E, q.1 ∈ Icc a b → q.2 ∈ U → ContDiffAt ℝ ∞ f q) :
    ∃ g : ℝ × E → ℝ, EqOn g f (Ici a ×ˢ univ) ∧
      ∀ p : ℝ × E, p.1 ≤ b → p.2 ∈ U → ContDiffAt ℝ ∞ g p := by
  obtain ⟨χ,hχ,_,h₁,_,hs⟩ := isCompact_singleton.exists_contDiff_cutoff_eventuallyEq_one
    isOpen_Iio (singleton_subset_iff.mpr (sub_pos.mpr hab))
  let G := fun z : ℝ × E => χ z.1 * f (a + z.1,z.2)
  have hg (q : ℝ × E) (hq : 0 ≤ q.1) (hu : q.2 ∈ U) : ContDiffAt ℝ ∞ G q := by
    by_cases h : q.1 ∈ tsupport χ
    · have hq' : a + q.1 ∈ Icc a b := ⟨le_add_of_nonneg_right hq,
        by linarith [show q.1 < b-a from hs h]⟩
      exact (hχ.comp contDiff_fst).contDiffAt.mul
        ((hf (a+q.1,q.2) hq' hu).comp (f:=fun z : ℝ × E => (a+z.1,z.2)) q
          ((contDiffAt_const.add contDiffAt_fst).prodMk contDiffAt_snd))
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto q).eventually
      (notMem_tsupport_iff_eventuallyEq.mp h)] with z hz
    change χ z.1 = 0 at hz
    simp [G,hz]
  let τ := fun z : ℝ × E => (z.1-a,z.2)
  have ht : ContDiff ℝ ∞ τ := (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
  let g := fun z : ℝ × E => if a ≤ z.1 then f z else seeleyExtension G (τ z)
  refine ⟨g,fun _ hz => ite_eq_left hz.1,?_⟩
  intro z hz hu
  have hc := (reflected ho hg (p:=τ z) hu).comp (f:=τ) z ht.contDiffAt
  rcases lt_trichotomy z.1 a with h|h|h
  · apply hc.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds h)] with p hp using ite_eq_right (not_le.mpr hp)
  · apply hc.congr_of_eventuallyEq
    have he : (τ z).1 = 0 := sub_eq_zero.mpr h
    filter_upwards [((continuous_fst.comp ht.continuous).tendsto z).eventually
      (he.symm ▸ h₁ 0 (mem_singleton _) : ∀ᶠ r in 𝓝 (τ z).1, χ r = 1)] with p hp
    change χ (τ p).1 = 1 at hp
    by_cases ha : a ≤ p.1
    · rw [show g p = f p from ite_eq_left ha,Function.comp_apply,
        seeleyExtension_of_nonneg G (show 0 ≤ (τ p).1 from sub_nonneg.mpr ha)]
      simp [G,hp,τ]
    exact ite_eq_right ha
  apply (hf z ⟨h.le,hz⟩ hu).congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
    (Ioi_mem_nhds h)] with p hp using ite_eq_left (le_of_lt hp)

theorem extension (hab : a < b) (ho : IsOpen U)
    (hf : ∀ q : ℝ × E, q.1 ∈ Icc a b → q.2 ∈ U → ContDiffAt ℝ ∞ f q) :
    ∃ g : ℝ × E → ℝ, EqOn g f (Icc a b ×ˢ univ) ∧
      ∀ p : ℝ × E, p.2 ∈ U → ContDiffAt ℝ ∞ g p := by
  obtain ⟨g,he,hg⟩ := left hab ho hf
  let τ := fun z : ℝ × E => (b-z.1,z.2)
  have ht : ContDiff ℝ ∞ τ := (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  have hh (q : ℝ × E) (hq : 0 ≤ q.1) (hu : q.2 ∈ U) :
      ContDiffAt ℝ ∞ (g ∘ τ) q :=
    (hg (τ q) (sub_le_self b hq) hu).comp _ ht.contDiffAt
  refine ⟨seeleyExtension (g ∘ τ) ∘ τ,?_,fun p hp =>
    (reflected ho hh (p:=τ p) hp).comp _ ht.contDiffAt⟩
  intro p hp
  rw [Function.comp_apply,seeleyExtension_of_nonneg _ (show 0 ≤ (τ p).1 from
    sub_nonneg.mpr hp.1.2),Function.comp_apply,show τ (τ p) = p by simp [τ]]
  exact he ⟨hp.1.1,mem_univ _⟩

end Strip

end ParabolicCurvature.Analysis.Polar
