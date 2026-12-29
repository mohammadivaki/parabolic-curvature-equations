module

public import ParabolicCurvature.LabelsChord
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # The image of the limiting embedding -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis

open LabelFlow Continuation Space

variable {n : ℕ} {F : Point n → ℝ} {Ω : Set (Point n)} {s u : ℝ → Ambient n → ℝ}
    {I : Set ℝ} {T t : ℝ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000


namespace NormalMotion

variable (P : NormalMotion F (Ici 0) u) {B : WeakLimit.Support (Ambient n) n}

theorem range_limit (hB : B.Strict) (hs : Converges u B.s)
    {Y : Directions n → Ambient n} (hc : Continuous Y)
    (hu : TendstoUniformly (fun t (y : Directions n) => P.X t y.val) Y atTop) :
    range Y = range B.embedding := by
  have hh (x : Directions n) : Tendsto (fun t => u t x.val) atTop (𝓝 (B.s x.val)) :=
    ((show Continuous (fun z : Point n => z.1.2.1) from continuous_fst.snd.fst).tendsto _).comp
      (data_tendsto (f:=u) (g:=B.s) (x:=x.val) (fun m => (hs m).tendsto_at x.prop))
  have hm (y : Directions n) : Y y ∈ Approximation.body (fun u => B.s u.val) := by
    intro x
    exact le_of_tendsto_of_tendsto ((hu.tendsto_at y).inner tendsto_const_nhds) (hh x)
      ((eventually_ge_atTop (0:ℝ)).mono fun _ ht => P.supporting ht y x)
  have he (x : Directions n) : ∃ y : Directions n, ⟪Y y,x.val⟫ = B.s x.val := by
    choose z hz using fun m : ℕ => (P.labels m (Nat.cast_nonneg m)).bijective.2 x
    obtain ⟨y,σ,hσ,hy⟩ := CompactSpace.tendsto_subseq z
    have ht : Tendsto (fun m => (σ m : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hσ.tendsto_atTop
    have h : TendstoUniformly (fun m (a : Directions n) => P.X (σ m) a.val) Y atTop :=
      Metric.tendstoUniformly_iff.mpr fun ε hε =>
        ht.eventually ((Metric.tendstoUniformly_iff.mp hu) ε hε)
    have h' : Tendsto _ atTop (𝓝 ⟪Y y,x.val⟫) := (h.tendsto_comp (hc.continuousAt (x:=y)) hy).inner
      (tendsto_const_nhds (x:=x.val))
    refine ⟨y,tendsto_nhds_unique h' (((hh x).comp ht).congr' ?_)⟩
    refine Eventually.of_forall fun m => ?_
    have h'' := P.support_value (show (σ m : ℝ) ∈ Ici 0 from Nat.cast_nonneg _) (z (σ m))
    rw [hz] at h''
    exact h''.symm
  apply Subset.antisymm
  · rintro _ ⟨y,rfl⟩
    obtain ⟨x,σ,hσ,hx⟩ := CompactSpace.tendsto_subseq (fun i : ℕ => P.ν i y)
    obtain ⟨z,hz⟩ := he x
    have ht : Tendsto (fun m => (σ m : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hσ.tendsto_atTop
    have h' := continuous_subtypeVal.continuousAt.tendsto.comp hx
    have hzy : ⟪Y z,x.val⟫ ≤ ⟪Y y,x.val⟫ := by
      refine le_of_tendsto_of_tendsto (((hu.tendsto_at z).comp ht).inner h')
        (((hu.tendsto_at y).comp ht).inner h') (Eventually.of_forall fun m => ?_)
      have ht' : (σ m : ℝ) ∈ Ici 0 := Nat.cast_nonneg _
      exact (P.supporting ht' z _).trans_eq (P.support_value ht' y).symm
    exact ⟨x,(B.eq_gauss (B.body_support hB) (hm y) x
      (le_antisymm (hm y x) (hz.symm.trans_le hzy))).symm⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := he x
  exact ⟨y,B.eq_gauss (B.body_support hB) (hm y) x hy⟩

theorem limit_embedding (hB : B.Strict) (hs : Converges u B.s)
    {a b ρ : ℝ} (ha : 0 < a)
    (hl : ∀ t ∈ Ici 0, ∀ x : Directions n, a ≤ u t x.val)
    (hb : ∀ t ∈ Ici 0, ∀ y : Directions n, ‖P.X t y.val‖ ≤ b)
    (hf : ∀ t ∈ Ici 0, ∀ x : Directions n, 0 ≤ F (data (u t) x.val))
    (hρ : 0 < ρ) (hr : ∀ t ∈ Ici 0, ∀ w, ∃ r, PrincipalRadii (fun x => u t x.val) w r ∧
        ∀ i, ρ ≤ r i) :
    ∃ Y : Directions n → Ambient n, IsClosedEmbedding Y ∧ range Y = range B.embedding ∧
      TendstoUniformly (fun t (y : Directions n) => P.X t y.val) Y atTop := by
  obtain ⟨Y,hc,hi,hu⟩ := P.uniform_convergence ha hl hb hf hρ hr
  exact ⟨Y,hc.isClosedEmbedding hi,P.range_limit hB hs hc hu,hu⟩

end NormalMotion

end ParabolicCurvature.Analysis
