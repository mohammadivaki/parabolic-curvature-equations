import ParabolicCurvature.GraphFrame
import ParabolicCurvature.MotionLift
import ParabolicCurvature.MatrixSpeed

/-! # Compatibility on the spatial lines and the past time ray

The patch label at a nearby point is its time and unit normal. The
change-of-frame identities match its inverse trace with the value at
that label and bound each directional normal curvature. -/

noncomputable section

open Set Filter Topology
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis
open ParabolicCurvature.Evolution

variable {n : ℕ} {u : ℝ → Ambient n → ℝ} {T : ℝ} {G : Point n → ℝ}

private theorem past_near {x : Cylinder n T} (p : GraphPatch G u x.1 x.2)
    (B : WeakLimit.Support (Ambient n) n) (hx : 0 < (x.1:ℝ))
    {Q : PatchSpace n → Prop}
    (h : ∀ᶠ y in 𝓝 ((x.1:ℝ),(0 : Ambient n)), y.1 ∈ Icc 0 T → Q y) :
    (p.chart B).InPast Q := by
  let c := p.chart B
  have ht (v : PatchSpace n) : Tendsto (fun s : ℝ => c.z + s • v) (𝓝 0) (𝓝 c.z) := by
    have hc : Continuous (fun s : ℝ => c.z + s • v) := by fun_prop
    simpa only [zero_smul,add_zero] using hc.tendsto 0
  have hz : ∀ᶠ y in 𝓝 c.z, y.1 ∈ Icc 0 T → Q y := h
  constructor
  · filter_upwards [((ht (-c.t)).eventually hz).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds hx).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with s hs h₁ h₂
    apply hs
    change (x.1:ℝ) + s * (-(1:ℝ)) ∈ Icc 0 T
    have hpos : 0 < s := h₂
    constructor <;> linarith [x.1.prop.2]
  intro i
  filter_upwards [(ht (c.e i)).eventually hz] with s hs
  apply hs
  change (x.1:ℝ) + s * 0 ∈ Icc 0 T
  simp

theorem exists_patch (B : Icc (0:ℝ) T → WeakLimit.Support (Ambient n) n)
    (he : ∀ t, (B t).s = u t) (hs : ∀ t, (B t).Strict)
    (P : ∀ x : Cylinder n T, GraphPatch G u x.1 x.2)
    {F : (Fin n → ℝ) → ℝ} (k : ∀ x, Curvature ((P x).chart (B x.1)))
    (hm : ∀ x, MixedSpectral (k x).F F) :
    ∃ patch : Cylinder n T → PatchSpace n → Cylinder n T,
      ∀ x : Cylinder n T, 0 < (x.1:ℝ) → ((P x).chart (B x.1)).InPast fun y =>
        y.1 = ((patch x y).1 : ℝ) ∧ (P x).N y = (patch x y).2.val ∧
        (P x).X y = LabelFlow.G u (sliceTime x.1 y.1) ((P x).N y) ∧
        (k x).value y = F (((P (patch x y)).chart (B (patch x y).1)).κ) ∧
        traceB ((P x).inv (B x.1)) y =
          traceB ((P (patch x y)).inv (B (patch x y).1))
            (((P (patch x y)).chart (B (patch x y).1)).z) ∧
        ∀ i, ∃ j, ((P x).chart (B x.1)).h i i y / ((P x).chart (B x.1)).g i i y ≤
          (((P (patch x y)).chart (B (patch x y).1)).κ j) := by
  classical
  let patch (x : Cylinder n T) (y : PatchSpace n) : Cylinder n T :=
    if h : y.1 ∈ Icc 0 T ∧ ‖(P x).N y‖ = 1 then
      (⟨y.1,h.1⟩,⟨(P x).N y,Metric.mem_sphere.mpr (by rw [dist_zero_right]; exact h.2)⟩)
    else x
  have hv (x : Cylinder n T) :
      traceB ((P x).inv (B x.1)) (((P x).chart (B x.1)).z) = ∑ i, (B x.1).radii x.2 i := by
    have h := ((P x).change (B x.1) (he _) (hs _)).self_of_nhds
    obtain ⟨_,_,_,ht,_⟩ := h x.2 (P x).center (B x.1)
      (by rw [GraphPatch.slice_self]; exact he _) (hs _)
    exact ht
  refine ⟨patch,fun x hx => ?_⟩
  apply past_near (P x) (B x.1) hx
  filter_upwards [(P x).unit,(P x).change (B x.1) (he _) (hs _),(P x).image] with y hy hc hi
  intro ht
  have h : y.1 ∈ Icc 0 T ∧ ‖(P x).N y‖ = 1 := ⟨ht,hy⟩
  have hn : (P x).N y = (patch x y).2.val := by simp only [patch,dite_eq_left h]
  have hr : (B (patch x y).1).s = u (sliceTime x.1 y.1) := by
    rw [he,sliceTime,ite_eq_right hx.ne']
    simp only [patch,dite_eq_left h]
  obtain ⟨R,hR₁,hR₂,hB,hκ⟩ := hc _ hn _ hr (hs _)
  refine ⟨by simp only [patch,dite_eq_left h],hn,hi,?_,hB.trans (hv (patch x y)).symm,hκ⟩
  exact hm x _ (fun i => inv_pos.mpr (hs (patch x y).1 (patch x y).2 i)) _ R hR₁ hR₂

end ParabolicCurvature.Analysis
