import ParabolicCurvature.LabelsImage
import ParabolicCurvature.LabelsUnique
import ParabolicCurvature.Monotone

/-! # The limit in the original parametrization of the Euclidean motion -/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis

open LabelFlow Continuation Space

variable {n : ℕ} {a b d : ℝ} {F : (Fin n → ℝ) → ℝ} {f : PrescribedData n}
    {G : Point n → ℝ} {Ω : Set (Point n)} {s : Ambient n → ℝ}
    {L : Law} {u : ℝ → Ambient n → ℝ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

private theorem principal_lower {B : WeakLimit.Support (Ambient n) n} (hB : B.Strict)
    (x : Directions n) {r : Fin n → ℝ} (hr : Radii (data B.s x.val) r)
    (hd : ∀ i, d ≤ r i) (i : Fin n) : d ≤ B.radii x i := by
  obtain ⟨_,e,he,hf⟩ := data_radii B hB x
  have hh := radii_lower hr hd (e i)
  have he' : Short.projection (data B.s x.val).1.1 (e i) = e i := by
    rw [Short.projection_apply,Newton.project,he.normal i,zero_smul,sub_zero]
  have hi : ⟪e i,(data B.s x.val).1.2.2 (e i)⟫ = B.radii x i := by
    simpa [Newton.diag] using congrFun (congrFun hf i) i
  have hi' := he.orth i i
  rw [real_inner_self_eq_norm_sq,ite_eq_left rfl] at hi'
  rw [he',hi',mul_one,hi] at hh
  exact hh

theorem normal_of_control (E : ExtendedSpeed L F f G Ω) (hF : Assumption31i F)
    (B : Barriers f a b) (A : CurvatureControl G Ω a) (H : Global G Ω u)
    (hu : u 0 = fun _ => a) {M : WeakLimit.Support (Ambient n) n} (hM : M.Strict)
    (hs : Converges u M.s) :
    ∃ P : NormalMotion G (Ici 0) u,
      (∀ w, Global G Ω w → w 0 = (fun _ => a) → ∀ Q : NormalMotion G (Ici 0) w,
        ∀ t ∈ Ici 0, P.ν t = Q.ν t ∧ ∀ y : Directions n, P.X t y.val = Q.X t y.val) ∧
      (∀ y : Directions n, P.X 0 y.val = a • y.val ∧
        IntegrableOn (fun t => dt P.X t y.val) (Ioi 0)) ∧
      ∃ Y : Directions n → Ambient n, IsClosedEmbedding Y ∧ range Y = range M.embedding ∧
        TendstoUniformly (fun t (y : Directions n) => P.X t y.val) Y atTop := by
  have hT (t : ℝ) (ht : t ∈ Ici 0) : 0 < t+1 := add_pos_of_nonneg_of_pos ht one_pos
  have hI (t : ℝ) (ht : t ∈ Ici 0) : t ∈ Icc 0 (t+1) := ⟨ht,(lt_add_one _).le⟩
  have hc (t : ℝ) (ht : t ∈ Ici 0) : ∃ C : WeakLimit.Support (Ambient n) n, C.s = u t ∧ C.Strict :=
    support_model ((H _ (hT t ht)).smooth (hI t ht))
      (fun x => E.spectral.strict ((H _ (hT t ht)).eqn t (hI t ht) x).1)
  obtain ⟨P⟩ := H.normal_motion E.domain E.smooth hc
  have hpos (t : ℝ) (ht : t ∈ Ici 0) (y : Directions n) :
      P.X t y.val = position (data (u t) (P.ν t y).val) := by
    obtain ⟨C,hc',_⟩ := hc t ht
    rw [P.position t ht,LabelFlow.gauss_eq hc',← hc',data_position]
  have hl (t : ℝ) (ht : t ∈ Ici 0) (x : Directions n) : a ≤ u t x.val :=
    (height_bounds E hF B (H _ (hT t ht)) hu (hI t ht) x).1.1
  have hb (t : ℝ) (ht : t ∈ Ici 0) (y : Directions n) : ‖P.X t y.val‖ ≤ b := by
    rw [hpos t ht]
    exact (height_bounds E hF B (H _ (hT t ht)) hu (hI t ht) _).2.2
  have hf (t : ℝ) (ht : t ∈ Ici 0) (x : Directions n) : 0 ≤ G (data (u t) x.val) :=
    (flow_sign E hF B (H _ (hT t ht)) hu (hT t ht) x).2 _ (hI t ht)
  obtain ⟨d,D,hd,_,h⟩ := A
  have hr (t : ℝ) (ht : t ∈ Ici 0) (x : Directions n) :
      ∃ r, PrincipalRadii (fun w => u t w.val) x r ∧ ∀ i, d ≤ r i := by
    obtain ⟨C,he,hC⟩ := hc t ht
    obtain ⟨r,hr,hb'⟩ := h _ (hT t ht) u hu (H _ (hT t ht)) t ⟨ht,lt_add_one _⟩ x
    rw [← he] at hr ⊢
    exact ⟨C.radii x,⟨hC x,C.principal x⟩,principal_lower hC x hr (fun i => (hb' i).1)⟩
  refine ⟨P,fun w hw h₀ Q => P.unique Q H hw E.domain E.smooth
    (E.spectral.parabolic hF E.domain E.smooth) (hu.trans h₀.symm) hc,fun y => ?_,
    P.limit_embedding hM hs B.inner hl hb hf hd hr⟩
  have ht : (0:ℝ) ∈ Ici 0 := mem_Ici.mpr le_rfl
  refine ⟨?_,P.finite_length B.inner hl hb hf y⟩
  rw [hpos _ ht,P.start,hu,constant_position]

end ParabolicCurvature.Analysis
