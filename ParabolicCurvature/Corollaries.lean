import ParabolicCurvature.EuclideanLaws
import ParabolicCurvature.Root
import ParabolicCurvature.RootMatrix

/-! # Deductions of Corollaries 3.4 and 3.5 from the Euclidean part of Theorem 3.2 -/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

open ChristoffelMinkowski.Spherical
open Real

variable {n k : ℕ} {a p q : ℝ} {φ : Ambient n → ℝ}

open Analysis Evolution

theorem prescribed_measure {g : Ambient n × Ambient n → ℝ} (hk : 1 ≤ k)
    (hkn : k ≤ n) (hp : p + k < a) (hφ : PositiveSmooth φ) (hg : AngularData g φ k a) :
    ∃ M : EuclideanSurface n, ∀ u, sigma k (M.κ u) =
      (M.s u)^p / ‖M.X u.val‖^a * g (M.X u.val,u.val) := by
  obtain ⟨l,L,h⟩ := root_annulus hk hkn hp hφ hg
  obtain ⟨hF,hF'⟩ := normalizedRoot_structure hk hkn
  let f : PrescribedData n := fun z => (reciprocalRoot a p k g z)⁻¹
  have he : Agrees (radialDatum f) (reciprocalRoot a p k g) l L :=
    fun s _ x _ v => radialDatum_unit f s x v
  obtain ⟨M,hM⟩ := theorem_3_2_euclidean (angular_extended_root (p:=p) hk hkn hg)
    (root_matrixSpeed hk hkn) hF hF' h he
  have hm := fun u => (hM u).2
  refine ⟨M,fun u => ?_⟩
  have hs : 0 < M.s u := M.pos u
  have hx := M.ne_zero u
  have hu := hg.positive _ hx u
  have hn := norm_pos_iff.mpr hx
  rw [← normalizedRoot_eq_iff hk hkn (M.strictlyConvex u) (by positivity),hm,
    reciprocalRoot_inv hs hx hu]

/-- The strict convexity hypothesis in Corollary 3.4, expressed by the
positive definite spatial Hessian in (3.1) off the origin. -/
def positionConvex (k : ℕ) (φ : Ambient n → ℝ) : Prop :=
  ∀ (x : Ambient n), x ≠ 0 → ∀ v, v ≠ 0 →
    0 < lineHessian (fun y => ‖y‖^(((n:ℝ)+1)/k) * φ (angle y)^(-(k:ℝ)⁻¹)) x v

theorem corollary_3_4
    (hk : 1 ≤ k) (hkn : k ≤ n) (hp : p + k < (n:ℝ) + 1)
    (hφ : PositiveSmooth φ) (hc : positionConvex k φ) :
    ∃ M : EuclideanSurface n, ∀ u, sigma k (M.κ u) =
      (M.s u)^p / ‖M.X u.val‖^((n:ℝ)+1) * φ (angle (M.X u.val)) := by
  let g := fun z : Ambient n × Ambient n => φ (angle z.1)
  apply prescribed_measure (g:=g) hk hkn hp hφ
  constructor
  · intro x hx _
    exact hφ.positive ⟨_,angle_unit hx⟩
  · intro x hx u
    exact ((hφ.smooth ⟨_,angle_unit hx⟩).comp x (angle_smooth hx)).comp
      (x,u.val) (f:=Prod.fst) contDiffAt_fst
  · intro t ht u
    exact congrArg φ (angle_smul u ht)
  · intro x hx _ v hv
    exact hc x hx v hv

theorem normal_angular_data (hk : 1 ≤ k) (ha : (k:ℝ) < a) (hφ : PositiveSmooth φ) :
    AngularData (fun z => φ z.2) φ k a := by
  constructor
  · exact fun _ _ u => hφ.positive u
  · exact fun x _ u => (hφ.smooth u).comp (x,u.val) (f:=Prod.snd) contDiffAt_snd
  · exact fun _ _ _ => rfl
  · intro x hx u v hv
    have hr : 1 < a / k := (one_lt_div (by positivity : 0 < (k:ℝ))).mpr ha
    have he := norm_power_positive hr hx hv
    simp only [lineHessian,spatialPower]
    rw [deriv_mul_const_field',deriv_mul_const_field]
    exact mul_pos he (rpow_pos_of_pos (hφ.positive u) _)

theorem normal_measure (hk : 1 ≤ k)
    (hkn : k ≤ n) (ha : (k:ℝ) < a) (hp : p + k < a) (hφ : PositiveSmooth φ) :
    ∃ M : EuclideanSurface n, ∀ u, ‖M.X u.val‖^a * sigma k (M.κ u) =
      (M.s u)^p * φ u.val := by
  obtain ⟨M,hM⟩ := prescribed_measure hk hkn hp hφ
    (normal_angular_data hk ha hφ)
  refine ⟨M,fun u => ?_⟩
  have hn := (rpow_pos_of_pos (norm_pos_iff.mpr (M.ne_zero u)) a).ne'
  rw [hM,← mul_assoc,mul_div_cancel₀ _ hn]

/-- Equation (3.4). -/
theorem corollary_3_5_dual
    (hk : 1 ≤ k) (hkn : k ≤ n) (hq : q + k < (n:ℝ)) (hφ : PositiveSmooth φ) :
    ∃ M : EuclideanSurface n, ∀ u, ‖M.X u.val‖^((n:ℝ)+1-q) * sigma k (M.κ u) =
      M.s u * φ u.val := by
  simpa only [Real.rpow_one] using normal_measure (a:=(n:ℝ)+1-q) (p:=1)
    hk hkn (by linarith) (by linarith) hφ

/-- Equation (3.5). -/
theorem corollary_3_5_lp
    (hk : 1 ≤ k) (hkn : k ≤ n) (hp : (k:ℝ) - n < p) (hφ : PositiveSmooth φ) :
    ∃ M : EuclideanSurface n, ∀ u, ‖M.X u.val‖^((n:ℝ)+1) * sigma k (M.κ u) =
      (M.s u)^(1-p) * φ u.val :=
  normal_measure hk hkn
    (by linarith [show (k:ℝ) ≤ n by exact_mod_cast hkn]) (by linarith) hφ

end ParabolicCurvature
