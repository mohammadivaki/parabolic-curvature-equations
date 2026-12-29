import ParabolicCurvature.RootSpeed
import ParabolicCurvature.Prescribed

/-! # The extended speed in Corollaries 3.4 and 3.5 -/

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature

namespace Analysis

variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {f : PrescribedData n}
    {G : Point n → ℝ} {Ω : Set (Point n)} {L : Law}
    {z : Point n} {r : Fin n → ℝ} {e : Fin n → Ambient n}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

variable {k : ℕ}

theorem exists_extended_root (hk : 1 ≤ k) (hkn : k ≤ n)
    (hp : ∀ s : ℝ, 0 < s → ∀ x : Ambient n, x ≠ 0 → ∀ u : Ambient n, u ≠ 0 → 0 < f (s,x,u))
    (hs : ∀ s : ℝ, 0 < s → ∀ x : Ambient n, x ≠ 0 → ∀ u : Ambient n, u ≠ 0 →
      ContDiffAt ℝ ∞ f (s,x,u)) :
    ∃ G Ω, ExtendedSpeed .reciprocal (normalizedRoot k) f G Ω :=
  ⟨_,_,rootSpeed_extended .reciprocal hk hkn hp hs⟩

def radialDatum (f : PrescribedData n) : PrescribedData n :=
  fun z ↦ f (z.1,z.2.1,angle z.2.2)

theorem radialDatum_unit (f : PrescribedData n) (s : ℝ) (x : Ambient n) (u : Directions n) :
    radialDatum f (s,x,u.val) = f (s,x,u.val) := by
  simp [radialDatum,angle]

theorem extended_root_unit (hk : 1 ≤ k) (hkn : k ≤ n)
    (hp : ∀ s : ℝ, 0 < s → ∀ x : Ambient n, x ≠ 0 → ∀ u : Directions n, 0 < f (s,x,u.val))
    (hs : ∀ s : ℝ, 0 < s → ∀ x : Ambient n, x ≠ 0 → ∀ u : Directions n,
      ContDiffAt ℝ ∞ f (s,x,u.val)) :
    ExtendedSpeed .reciprocal (normalizedRoot k) (radialDatum f)
      (rootSpeed .reciprocal k (radialDatum f)) (rootDomain n) := by
  apply rootSpeed_extended _ hk hkn
  · exact fun s h x hx u hu ↦ hp s h x hx ⟨_,angle_unit hu⟩
  intro s h x hx u hu
  have hv : ContDiffAt ℝ ∞ (fun z : ℝ × Ambient n × Ambient n ↦ angle z.2.2) (s,x,u) :=
    (angle_smooth hu).comp (s,x,u) (f:=fun z : ℝ × Ambient n × Ambient n ↦ z.2.2)
      contDiffAt_snd.snd
  exact (hs s h x hx ⟨_,angle_unit hu⟩).comp (s,x,u)
    (f:=fun z : ℝ × Ambient n × Ambient n ↦ (z.1,z.2.1,angle z.2.2))
    (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk hv))

open Real

variable {a p : ℝ} {g : Ambient n × Ambient n → ℝ} {φ : Ambient n → ℝ}

theorem angular_extended_root (hk : 1 ≤ k) (hkn : k ≤ n)
    (ha : AngularData g φ k a) :
    let f : PrescribedData n := fun z ↦ (reciprocalRoot a p k g z)⁻¹
    ExtendedSpeed .reciprocal (normalizedRoot k) (radialDatum f)
      (rootSpeed .reciprocal k (radialDatum f)) (rootDomain n) := by
  have hc := rootScale_positive hk hkn
  have hp (s : ℝ) (hs : 0 < s) (x : Ambient n) (hx : x ≠ 0) (u : Directions n) :
      0 < reciprocalRoot a p k g (s,x,u.val) := by
    have hu := ha.positive x hx u
    have hv := norm_pos_iff.mpr hx
    simp only [reciprocalRoot,spatialPower]
    positivity
  apply extended_root_unit hk hkn
  · exact fun s hs x hx u ↦ inv_pos.mpr (hp s hs x hx u)
  intro s hs x hx u
  have hs' : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (rootScale n k * (t^p)^((k:ℝ)⁻¹))⁻¹) s :=
    (contDiffAt_const.mul ((contDiffAt_id.rpow_const_of_ne hs.ne').rpow_const_of_ne
      (rpow_pos_of_pos hs p).ne')).inv (mul_pos hc (rpow_pos_of_pos (rpow_pos_of_pos hs _) _)).ne'
  have hu : ContDiffAt ℝ ∞ (spatialPower a k g) (x,u.val) :=
    (((contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)).comp _
      contDiffAt_fst).mul ((ha.smooth x hx u).rpow_const_of_ne (ha.positive x hx u).ne')
  have hd : ContDiffAt ℝ ∞ (reciprocalRoot a p k g) (s,x,u.val) :=
    (hs'.comp (s,x,u.val) (f:=Prod.fst) contDiffAt_fst).mul
      (hu.comp (s,x,u.val) (f:=Prod.snd) contDiffAt_snd)
  exact hd.inv (hp s hs x hx u).ne'

end Analysis

end ParabolicCurvature
