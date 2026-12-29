import ParabolicCurvature.Height
import ParabolicCurvature.Analysis.Bridge

/-! # Weak barriers for a scalar curvature flow in Gauss map coordinates -/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open scoped RealInnerProductSpace
namespace Analysis

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

variable {n : ℕ} {a b T : ℝ} {F : (Fin n → ℝ) → ℝ} {f : PrescribedData n}
    {G : Point n → ℝ} {Ω : Set (Point n)} {s : Ambient n → ℝ}
    {L : Law} {u : ℝ → Ambient n → ℝ}

/-- The domain of the extended speed contains the positive supports
with positive definite tangent form. -/
def ContainsStrict (Ω : Set (Point n)) : Prop :=
  ∀ z, ‖z.1.1‖ = 1 → StrictJet z → z ∈ Ω

theorem ball_mem (hΩ : ContainsStrict Ω) (hb : 0 < b) (x : Directions n) :
    data (fun _ => b) x.val ∈ Ω := by
  refine hΩ (data (fun _ => b) x.val) ?_ ?_
  · exact unit_norm x
  refine ⟨hb,fun v hv => ?_⟩
  rw [show (data (fun _ => b) x.val).1.1 = x.val from rfl] at hv
  change 0 < ⟪v.val,(Short.state (fun _ => b) x.val).2.2 v.val⟫
  rw [Short.state_form _ _ _ _ hv hv]
  simpa [Newton.form,real_inner_self_eq_norm_sq] using hb

private theorem combination {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : c ∈ Icc (0:ℝ) 1) :
    0 < c * (a-b) + b := by
  rcases hc.1.eq_or_lt with he|he
  · rw [← he,zero_mul,zero_add]
    exact hb
  nlinarith [mul_pos he ha, mul_nonneg (sub_nonneg.mpr hc.2) hb.le]

theorem strict_linked (hΩ : ContainsStrict Ω) {g : Ambient n → ℝ}
    (hs : ∀ x : Directions n, StrictJet (data s x.val))
    (hg : ∀ x : Directions n, StrictJet (data g x.val)) : Linked Ω s g := by
  intro r hr x
  refine hΩ (betweenData s g r x.val) ?_ ?_
  · rw [between_base,unit_norm]
  refine ⟨combination (hs x).1 (hg x).1 hr,fun v hv => ?_⟩
  rw [between_base] at hv
  change 0 < ⟪v.val,r • ((data s x.val).1.2.2 v.val - (data g x.val).1.2.2 v.val) +
    (data g x.val).1.2.2 v.val⟫
  rw [inner_add_right,real_inner_smul_right,inner_sub_right]
  exact combination ((hs x).2 v hv) ((hg x).2 v hv) hr

theorem compare_constant (H : Flow G Ω (Icc 0 T) u) (ho : IsOpen Ω)
    (hg : ContDiffOn ℝ ∞ G Ω) (he : Parabolic G Ω)
    (hl : ∀ t ∈ Icc 0 T, Linked Ω (u t) (fun _ => b)) {α : ℝ}
    (h₀ : ∀ x : Directions n, α * (u 0 x.val - b) ≤ 0)
    (hs : ∀ x : Directions n, α * G (data (fun _ => b) x.val) ≤ 0)
    (t : Icc (0:ℝ) T) (x : Directions n) : α * (u t x.val - b) ≤ 0 := by
  let Q := Icc (0:ℝ) T × Icc (0:ℝ) 1 × Directions n
  let p := fun q : Q => betweenData (u q.1) (fun _ => b) q.2.1 q.2.2.val
  have hc : Continuous (fun q : Q => (q.1,q.2.2)) :=
    continuous_fst.prodMk continuous_snd.snd
  have hb : Continuous (fun q : Q => data (fun _ => b) q.2.2.val) := by
    refine continuous_iff_continuousAt.mpr fun q => ?_
    exact (data_cd (s:=fun _ => b) (fun _ => contDiffAt_const) q.2.2).continuousAt.comp (f:=fun a : Q => a.2.2.val)
      (continuous_subtypeVal.comp continuous_snd.snd).continuousAt
  have hp : Continuous p :=
    ((continuous_subtypeVal.comp continuous_snd.fst).smul
      ((H.dataContinuous.comp hc).sub hb)).add hb
  obtain ⟨C,hC⟩ := Flow.potential ho hg hp (fun q => hl q.1 q.1.prop q.2.1 q.2.1.prop q.2.2)
    (continuous_subtypeVal.comp continuous_snd.snd)
  let w := fun r y => u r y - b
  have hw : Continuous (fun q : Directions n × Icc (0:ℝ) T => w q.2 q.1.val) :=
    ((H.dataContinuous.comp continuous_swap).fst.snd.fst).sub continuous_const
  refine signed_maximum (u:=w) (a:=α) (C:=C) hw h₀ ?_ t x
  intro r hr y hw' hm
  have hr' := Ioc_subset_Icc_self hr
  refine ⟨_,((H.eqn r hr' y).2.sub_const b),?_⟩
  have hh := between_max (a:=α) (x:=y) ho hg he (hl r hr')
    ((H.smooth hr' y).of_le (by simp)) contDiffAt_const
    (C:=C) (fun c h => hC (⟨r,hr'⟩,⟨c,h⟩,y)) hw' hm
  rw [mul_sub] at hh
  exact lt_of_le_of_lt (by linarith only [hs y]) hh

end Analysis
end ParabolicCurvature
