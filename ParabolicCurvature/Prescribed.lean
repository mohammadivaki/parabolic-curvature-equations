import ParabolicCurvature.Euclidean

/-! # Scaling and the prescribed curvature measure equations -/
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

open ChristoffelMinkowski.Spherical
open Real

variable {n k : ℕ} {a p : ℝ} {g : Ambient n × Ambient n → ℝ} {φ : Ambient n → ℝ}

def spatialPower (a : ℝ) (k : ℕ) (g : Ambient n × Ambient n → ℝ) (z : Ambient n × Ambient n) :=
  ‖z.1‖^(a/k) * g z ^ (-(k:ℝ)⁻¹)

def reciprocalRoot (a p : ℝ) (k : ℕ) (g : Ambient n × Ambient n → ℝ) : PrescribedData n :=
  fun z => (rootScale n k * (z.1 ^ p)^((k:ℝ)⁻¹))⁻¹ * spatialPower a k g z.2

theorem reciprocalRoot_inv {s : ℝ} {x u : Ambient n}
    (hs : 0 < s) (hx : x ≠ 0) (hg : 0 < g (x,u)) :
    (reciprocalRoot a p k g (s,x,u))⁻¹ =
      rootScale n k * (s^p / ‖x‖^a * g (x,u))^((k:ℝ)⁻¹) := by
  have hn := norm_pos_iff.mpr hx
  simp only [reciprocalRoot,spatialPower]
  rw [Real.mul_rpow (by positivity) hg.le, Real.div_rpow (by positivity) (by positivity),
    ← rpow_mul hn.le, div_eq_mul_inv a, rpow_neg hg.le,mul_inv, inv_inv,mul_inv,inv_inv]
  ring

theorem root_sphere {r : ℝ} (hr : 0 < r) (u : Directions n) (hu : 0 < φ u.val)
    (hg : g (r • u.val,u.val) = φ u.val) :
    (reciprocalRoot a p k g (r,r • u.val,u.val))⁻¹ =
      r^((p-a)/k) * (rootScale n k * φ u.val ^ ((k:ℝ)⁻¹)) := by
  have hx : ‖r • u.val‖ = r := by rw [norm_smul,unit_norm,Real.norm_eq_abs,abs_of_pos hr,mul_one]
  rw [reciprocalRoot_inv hr (norm_pos_iff.mp (hr.trans_eq hx.symm)) (hu.trans_eq hg.symm),
    hx,hg,← rpow_sub hr,mul_rpow (by positivity) hu.le,
    ← rpow_mul hr.le,div_eq_mul_inv]
  ring

/-- Smooth angular factor and the spatial part of (3.1). -/
structure AngularData (g : Ambient n × Ambient n → ℝ) (φ : Ambient n → ℝ)
    (k : ℕ) (a : ℝ) : Prop where
  positive : ∀ (x : Ambient n), x ≠ 0 → ∀ u : Directions n, 0 < g (x,u.val)
  smooth : ∀ (x : Ambient n), x ≠ 0 → ∀ u : Directions n, ContDiffAt ℝ ∞ g (x,u.val)
  diag : ∀ t : ℝ, 0 < t → ∀ u : Directions n, g (t • u.val,u.val) = φ u.val
  convex : ∀ (x : Ambient n), x ≠ 0 → ∀ (u : Directions n) (v : Ambient n), v ≠ 0 →
    0 < lineHessian (fun y => spatialPower a k g (y,u.val)) x v

theorem root_annulus (hk : 1 ≤ k) (hkn : k ≤ n) (hp : p + k < a)
    (hφ : PositiveSmooth φ) (hg : AngularData g φ k a) :
    ∃ l L : ℝ, EuclideanData (reciprocalRoot a p k g) l L := by
  have hn : 0 < n := by omega
  have hk' : (0:ℝ) < k := by positivity
  have hd : (p-a)/k < -1 := (div_lt_iff₀ hk').mpr (by linarith)
  have hc := rootScale_positive hk hkn
  let ψ := fun u : Directions n => rootScale n k * φ u.val ^ ((k:ℝ)⁻¹)
  have hψ : Continuous ψ :=
    continuous_const.mul (hφ.continuous.rpow_const (fun u => Or.inl (hφ.positive u).ne'))
  let _ := directions_nonempty n
  obtain ⟨l,L,hl,hL,h₁,h₂⟩ := homogeneous_barriers hn hd hψ
    (fun u => mul_pos hc (rpow_pos_of_pos (hφ.positive u) _))
  have nx (x : Ambient n) (hx : ‖x‖ ∈ Icc l L) := norm_pos_iff.mp (hl.trans_le hx.1)
  refine ⟨l,L,hl,hL,?_,?_,?_,?_,?_⟩
  · intro s hs x hx u
    have hu := hg.positive x (nx x hx) u
    have hn' := hl.trans_le hx.1
    simp only [reciprocalRoot,spatialPower]
    positivity
  · intro s hs x hx u
    have h₀ := nx x hx
    have hs' : ContDiffAt ℝ ∞ (fun t : ℝ => (rootScale n k * (t^p)^((k:ℝ)⁻¹))⁻¹) s :=
      (contDiffAt_const.mul ((contDiffAt_id.rpow_const_of_ne hs.ne').rpow_const_of_ne
        (rpow_pos_of_pos hs p).ne')).inv (mul_pos hc (rpow_pos_of_pos (rpow_pos_of_pos hs _) _)).ne'
    have h₃ : ContDiffAt ℝ ∞ (spatialPower a k g) (x,u.val) :=
      (((contDiffAt_norm ℝ h₀).rpow_const_of_ne (norm_ne_zero_iff.mpr h₀)).comp _
        contDiffAt_fst).mul ((hg.smooth x h₀ u).rpow_const_of_ne (hg.positive x h₀ u).ne')
    exact (hs'.comp (s,x,u.val) (f:=Prod.fst) contDiffAt_fst).mul (h₃.comp (s,x,u.val) (f:=Prod.snd) contDiffAt_snd)
  · intro s hs x hx u v hv
    have hb := hg.convex x (nx x hx) u v hv
    simp only [reciprocalRoot,lineHessian]
    rw [deriv_const_mul_field',deriv_const_mul_field]
    exact mul_pos (by positivity) hb
  · intro u
    rw [root_sphere hl u (hφ.positive u) (hg.diag _ hl u)]
    exact (h₁ u).le
  · intro u
    have ht := hl.trans hL
    rw [root_sphere ht u (hφ.positive u) (hg.diag _ ht u)]
    exact (h₂ u).le

theorem prescribed_measure_of_existence (H : EuclideanExistence n) (hk : 1 ≤ k)
    (hkn : k ≤ n) (hp : p + k < a) (hφ : PositiveSmooth φ) (hg : AngularData g φ k a) :
    ∃ M : EuclideanSurface n, ∀ u, sigma k (M.κ u) =
      (M.s u)^p / ‖M.X u.val‖^a * g (M.X u.val,u.val) := by
  obtain ⟨l,L,h⟩ := root_annulus hk hkn hp hφ hg
  obtain ⟨hF,hF'⟩ := normalizedRoot_structure hk hkn
  obtain ⟨M,hm⟩ := H _ hF hF' _ l L h
  refine ⟨M,fun u => ?_⟩
  have hs : 0 < M.s u := M.pos u
  have hx := M.ne_zero u
  have hu := hg.positive _ hx u
  have hn := norm_pos_iff.mpr hx
  rw [← normalizedRoot_eq_iff hk hkn (M.strictlyConvex u) (by positivity),hm,
    reciprocalRoot_inv hs hx hu]

end ParabolicCurvature
