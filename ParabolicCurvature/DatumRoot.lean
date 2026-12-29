import ParabolicCurvature.DatumMotion
import ParabolicCurvature.SpectralExamples
import ParabolicCurvature.Root

/-! # The Euclidean motion for the data of Corollaries 3.4 and 3.5 -/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature

namespace Analysis
open ParabolicCurvature.Evolution

variable {n : ℕ} {a b T q : ℝ} {F : (Fin n → ℝ) → ℝ} {P f : PrescribedData n}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000


open LabelFlow Continuation Space Real

variable {k : ℕ} {p d : ℝ} {g : Ambient n × Ambient n → ℝ} {φ : Ambient n → ℝ}

theorem smoothAnnulus_root (hk : 1 ≤ k) (hkn : k ≤ n) (ha : 0 < a) (hg : AngularData g φ k d) :
    SmoothAnnulus (reciprocalRoot d p k g) a b := by
  let U : Set (Args (Ambient n)) := {z | 0 < z.1 ∧ z.2.1 ≠ 0 ∧ z.2.2 ≠ 0}
  have hu : IsOpen U := by
    change IsOpen ({z : Args (Ambient n) | 0 < z.1} ∩ ({z | z.2.1 ≠ 0} ∩ {z | z.2.2 ≠ 0}))
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_ne_fun continuous_snd.fst continuous_const).inter
        (isOpen_ne_fun continuous_snd.snd continuous_const))
  have hi : rangeSet n a b ⊆ U := by
    intro z hz
    refine ⟨ha.trans_le hz.1.1,norm_pos_iff.mp (ha.trans_le hz.2.1.1),?_⟩
    exact norm_pos_iff.mp (by rw [unit_norm (⟨_,hz.2.2⟩ : Directions n)]; exact one_pos)
  refine ⟨radialDatum (reciprocalRoot d p k g),U,hu,hi,?_,fun z hz ↦
    radialDatum_unit _ _ _ ⟨_,hz.2.2⟩⟩
  rintro ⟨s,x,v⟩ ⟨hs,hx,hv⟩
  change 0 < s at hs
  change x ≠ 0 at hx
  change v ≠ 0 at hv
  have hc := rootScale_positive hk hkn
  let u : Directions n := ⟨_,angle_unit hv⟩
  have hs' : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (rootScale n k * (t^p)^((k:ℝ)⁻¹))⁻¹) s :=
    (contDiffAt_const.mul ((contDiffAt_id.rpow_const_of_ne hs.ne').rpow_const_of_ne
      (rpow_pos_of_pos hs p).ne')).inv (mul_pos hc (rpow_pos_of_pos (rpow_pos_of_pos hs _) _)).ne'
  have hg' : ContDiffAt ℝ ∞ (spatialPower d k g) (x,u.val) :=
    (((contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)).comp _
      contDiffAt_fst).mul ((hg.smooth x hx u).rpow_const_of_ne (hg.positive x hx u).ne')
  have hv' : ContDiffAt ℝ ∞ (fun z : Args (Ambient n) ↦ angle z.2.2) (s,x,v) :=
    (angle_smooth hv).comp (s,x,v) (f:=fun z : Args (Ambient n) ↦ z.2.2) contDiffAt_snd.snd
  exact ((hs'.comp (s,x,v) (f:=Prod.fst) contDiffAt_fst).mul
    (hg'.comp (s,x,v) (f:=fun z : Args (Ambient n) ↦ (z.2.1,angle z.2.2))
      (contDiffAt_snd.fst.prodMk hv'))).contDiffWithinAt

theorem prescribed_motion (hk : 1 ≤ k) (hkn : k ≤ n) (hp : p+k < d)
    (hφ : PositiveSmooth φ) (hg : AngularData g φ k d) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧
    ∃ W : EuclideanMotion (normalizedRoot k) (reciprocalRoot d p k g)⁻¹ a b,
      (∀ Z : EuclideanMotion (normalizedRoot k) (reciprocalRoot d p k g)⁻¹ a b, ∀ t ∈ Ici 0,
        W.ν t = Z.ν t ∧ ∀ y : Directions n, W.X t y.val = Z.X t y.val) ∧
      (∀ y : Directions n, IntegrableOn (fun t ↦ dt W.X t y.val) (Ioi 0)) ∧
      ∃ (S : EuclideanSurface n) (v : Ambient n → ℝ) (Y : Directions n → Ambient n),
        Converges W.s v ∧ (∀ x, S.s x = v x.val) ∧
        IsClosedEmbedding Y ∧ range Y = range (fun x : Directions n ↦ S.X x.val) ∧
        TendstoUniformly (fun t (y : Directions n) ↦ W.X t y.val) Y atTop ∧
        ∀ x, S.s x ∈ Icc a b ∧ ‖S.X x.val‖ ∈ Icc a b ∧
          sigma k (S.κ x) = (S.s x)^p / ‖S.X x.val‖^d * g (S.X x.val,x.val) := by
  obtain ⟨l,L,h⟩ := root_annulus hk hkn hp hφ hg
  obtain ⟨hF,hi⟩ := normalizedRoot_structure hk hkn
  obtain ⟨W,hW,hv,S,v,Y,hc,hx,hY,hY',hT,hS⟩ :=
    theorem_3_2_motion_of_lift (normalizedRoot_lift hk hkn) hF hi h
      (smoothAnnulus_root hk hkn h.inner hg)
  refine ⟨l,L,h.inner,h.order,W,hW,hv,S,v,Y,hc,hx,hY,hY',hT,fun x ↦
    ⟨(hS x).1,(hS x).2.1,?_⟩⟩
  have hs : 0 < S.s x := S.pos x
  have hn := S.ne_zero x
  have hy := hg.positive _ hn x
  have hr := norm_pos_iff.mpr hn
  rw [← normalizedRoot_eq_iff hk hkn (S.strictlyConvex x) (by positivity),
    (hS x).2.2,reciprocalRoot_inv hs hn hy]

end Analysis

end ParabolicCurvature
