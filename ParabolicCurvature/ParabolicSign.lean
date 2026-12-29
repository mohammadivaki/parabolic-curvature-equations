module

public import ParabolicCurvature.Analysis.Speed
public import ParabolicCurvature.Analysis.Comparison
public import ParabolicCurvature.ParabolicConvergence

/-! # Preservation of the sign of the initial speed -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime

namespace ParabolicCurvature.Analysis

variable {α : ℝ≥0} {T : ℝ} {n : ℕ} {l M : ℝ} {hT : 0 < T}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

open LabelFlow Continuation

variable {G : Point n → ℝ} {Ω : Set (Point n)} {s : Ambient n → ℝ}
    {u v : ℝ → Ambient n → ℝ} {I J : Set ℝ} {R : ℝ}

namespace Flow

theorem potential {X : Type} [TopologicalSpace X] [CompactSpace X]
    (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ G Ω)
    {D : X → Point n} (hD : Continuous D) (hd : ∀ q, D q ∈ Ω)
    {Y : X → Ambient n} (hY : Continuous Y) :
    ∃ C : ℝ, ∀ q, fderiv ℝ G (D q) (constantJet (Y q)) < C := by
  have hV : Continuous (fun q => fderiv ℝ G (D q)) :=
    (hg.fderiv_of_isOpen (m:=∞) ho (by simp)).continuousOn.comp_continuous hD hd
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hV.clm_apply ((constantJet_cont n).comp hY)).continuousOn
  exact ⟨B+1,fun q => ((Real.le_norm_self _).trans (hB q trivial)).trans_lt (lt_add_one _)⟩

theorem sign_before (F : Flow G Ω (Icc 0 T) u) (ho : IsOpen Ω)
    (hg : ContDiffOn ℝ ∞ G Ω) (he : Parabolic G Ω) {a : ℝ}
    (h₀ : ∀ x : Directions n, a * G (data (u 0) x.val) ≤ 0)
    (hR : 0 < R) (hRT : R < T) (x : Directions n) :
    a * G (data (u R) x.val) ≤ 0 := by
  let D := fun q : Directions n × Icc (0:ℝ) R => data (u q.2) q.1.val
  have hh (t : Icc (0:ℝ) R) : (t:ℝ) ∈ Icc 0 T := ⟨t.prop.1,t.prop.2.trans hRT.le⟩
  have hD : Continuous D := by
    refine (mixed_data F.base).joint.continuousOn.comp_continuous
      ((continuous_subtypeVal.comp continuous_snd).prodMk
        (continuous_subtypeVal.comp continuous_fst)) (fun q => ?_)
    exact ⟨hh q.2,offZero_dir q.1⟩
  have hd (q) : D q ∈ Ω := (F.eqn _ (hh q.2) q.1).1
  obtain ⟨C,hC⟩ := potential ho hg hD hd (continuous_subtypeVal.comp continuous_fst)
  let w := radialSpeed G u
  have heq (r : ℝ) (z : Directions n) : w r z.val = G (data (u r) z.val) := by
    simp [w,radialSpeed,unit]
  have hw : Continuous (fun q : Directions n × Icc (0:ℝ) R => w q.2 q.1.val) :=
    (hg.continuousOn.comp_continuous hD hd).congr (fun q => (heq _ _).symm)
  rw [← heq]
  refine signed_maximum (u:=w) (a:=a) (C:=C) hw (fun y => by rw [heq]; exact h₀ y) ?_
    ⟨R,hR.le,le_rfl⟩ x
  intro r hr y hw' hmax
  let t : Icc (0:ℝ) R := ⟨r,hr.1.le,hr.2⟩
  have hpot : rate G (u r) y.val (constantJet y.val) < C := hC (y,t)
  have hv := mixed_speed F.base ho hg (fun t ht x => (F.eqn t ht x).1)
  have hs : ContDiffAt ℝ 2 (w r) y.val :=
    ((hv.slices r (hh t)).contDiffAt ((offZero_open n).mem_nhds (offZero_dir y))).of_le (by simp)
  have hE : Elliptic (rate G (u r)) := fun z => he _ (F.eqn _ (hh t) z).1
  have hb : a * rate G (u r) y.val (delta (w r) y.val) < C * (a * w r y.val) :=
    (at_max hE hs hmax).trans_lt (mul_lt_mul_of_pos_right hpot hw')
  have hy := F.speed_eqn ho hg (t:=r) ⟨hr.1,hr.2.trans_lt hRT⟩ y
  exact ⟨_,hy.hasDerivWithinAt,hb⟩

end Flow

theorem Global.signed (F : Global G Ω u) (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ G Ω)
    (he : Parabolic G Ω)
    (h₀ : (∀ x : Directions n, G (data (u 0) x.val) ≤ 0) ∨
      (∀ x : Directions n, 0 ≤ G (data (u 0) x.val))) : Signed G u := by
  intro x
  rcases h₀ with h|h
  · left
    intro t ht
    simpa using (F (t+1) (by positivity)).sign_before ho hg he
      (a:=1) (fun y => by simpa using h y) ht (lt_add_one _) x
  · right
    intro t ht
    simpa using (F (t+1) (by positivity)).sign_before ho hg he
      (a:=-1) (fun y => by simpa using h y) ht (lt_add_one _) x

end ParabolicCurvature.Analysis
