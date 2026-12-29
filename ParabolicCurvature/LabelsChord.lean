module

public import ParabolicCurvature.LabelsLimit
public import ChristoffelMinkowski.LabelUniqueness
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Tactic.FieldSimp

/-! # Chord estimates and convergence in the original parametrization

For outward normal motion the length of every chord increases. The
interior tangent balls bound the normal components of a chord by a
multiple of its squared length. The increase of the squared radial
distances controls the resulting exponent in Gronwall's inequality. -/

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

theorem supporting (P : NormalMotion F I u) (ht : t ∈ I) (y x : Directions n) :
    ⟪P.X t y.val,x.val⟫ ≤ u t x.val := by
  obtain ⟨z,rfl⟩ := (P.labels t ht).bijective.2 x
  rw [← P.support_value ht z]
  have he := (near_position (P.smooth t ht)).self_of_nhds
  rw [← he y,← he z]
  exact (P.outward t ht).supporting z y

theorem continuousAtTime (P : NormalMotion F I u) (ht : t ∈ I) :
    Continuous (fun y : Directions n => P.X t y.val) :=
  continuous_iff_continuousAt.mpr fun y => (P.smooth t ht y).continuousAt.comp
    (f:=fun z : Directions n => (t,z.val)) (continuous_const.prodMk continuous_subtypeVal).continuousAt

variable (P : NormalMotion F (Ici 0) u) {a b ρ : ℝ} (ha : 0 < a)
    (hl : ∀ t ∈ Ici 0, ∀ x : Directions n, a ≤ u t x.val)
    (hb : ∀ t ∈ Ici 0, ∀ y : Directions n, ‖P.X t y.val‖ ≤ b)
    (hf : ∀ t ∈ Ici 0, ∀ x : Directions n, 0 ≤ F (data (u t) x.val))
    (hρ : 0 < ρ) (hr : ∀ t ∈ Ici 0, ∀ w, ∃ r, PrincipalRadii (fun x => u t x.val) w r ∧
        ∀ i, ρ ≤ r i)

include hf

theorem expand (y z : Directions n) :
    MonotoneOn (fun t => ‖P.X t y.val - P.X t z.val‖^2) (Ici 0) := by
  let d := fun r => 2 * ⟪P.X r y.val - P.X r z.val,dt P.X r y.val - dt P.X r z.val⟫
  have hd (t) (ht : t ∈ Ici 0) :
      HasDerivAt (fun r => ‖P.X r y.val - P.X r z.val‖^2) (d t) t :=
    ((has_dt ((P.smooth t ht y).differentiableAt (by simp))).sub
      (has_dt ((P.smooth t ht z).differentiableAt (by simp)))).norm_sq
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=d) (convex_Ici _)
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hd r (interior_subset hr)).hasDerivWithinAt)
  intro t h
  have ht := interior_subset h
  have hc (y z : Directions n) : 0 ≤ ⟪P.X t y.val - P.X t z.val,dt P.X t y.val⟫ := by
    rw [P.derivative ht,real_inner_smul_right,inner_sub_left,P.support_value ht]
    exact mul_nonneg (hf _ ht _) (sub_nonneg.mpr (P.supporting ht z _))
  have hz := hc z y
  rw [← neg_sub,inner_neg_left] at hz
  unfold d
  rw [inner_sub_right]
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr ((neg_nonneg.mp hz).trans (hc y z)))

include ha hl hρ hr

private theorem chord_derivative (hρa : ρ ≤ a) (ht : t ∈ Ici 0) (y z : Directions n) :
    2 * a * ρ * ⟪P.X t y.val - P.X t z.val,dt P.X t y.val⟫ ≤
      ⟪P.X t y.val,dt P.X t y.val⟫ * ‖P.X t y.val - P.X t z.val‖^2 := by
  have hw : 2*ρ ≤ u t (P.ν t y).val + u t (-(P.ν t y)).val := by
    rw [two_mul]
    exact add_le_add (hρa.trans (hl _ ht _)) (hρa.trans (hl _ ht _))
  have hh := (Label.normal_chord hρ (hr t ht) hw (P.supporting ht y) (P.support_value ht y)
    (P.supporting ht z) (P.support_value ht z)).2
  rw [P.derivative ht,real_inner_smul_right,real_inner_smul_right,P.support_value ht]
  calc
    _ = F (data (u t) (P.ν t y).val) * a *
        (2 * ρ * ⟪P.X t y.val - P.X t z.val,(P.ν t y).val⟫) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (hl _ ht _) (hf _ ht _))
      hh (mul_nonneg (by positivity) (by
        rw [inner_sub_left,P.support_value ht]
        exact sub_nonneg.mpr (P.supporting ht z _))) (mul_nonneg (hf _ ht _) (ha.le.trans (hl _ ht _)))

include hb

private theorem chord_aux (hρa : ρ ≤ a) (ht : t ∈ Ici 0) (y z : Directions n) :
    ‖P.X t y.val - P.X t z.val‖^2 ≤
      Real.exp (2*b^2 / (2*a*ρ)) * ‖P.X 0 y.val - P.X 0 z.val‖^2 := by
  let f := fun r => ‖P.X r y.val - P.X r z.val‖^2
  let d := fun r => 2 * ⟪P.X r y.val - P.X r z.val,dt P.X r y.val - dt P.X r z.val⟫
  let g := fun r => (‖P.X r y.val‖^2 + ‖P.X r z.val‖^2) / (2*a*ρ)
  let e := fun r => (2 * ⟪P.X r y.val,dt P.X r y.val⟫ +
    2 * ⟪P.X r z.val,dt P.X r z.val⟫) / (2*a*ρ)
  have hd (r) (h : r ∈ Ici 0) : HasDerivAt f (d r) r :=
    ((has_dt ((P.smooth r h y).differentiableAt (by simp))).sub
      (has_dt ((P.smooth r h z).differentiableAt (by simp)))).norm_sq
  have he (r) (h : r ∈ Ici 0) : HasDerivAt g (e r) r :=
    (((has_dt ((P.smooth r h y).differentiableAt (by simp))).norm_sq.add
      (has_dt ((P.smooth r h z).differentiableAt (by simp))).norm_sq)).div_const _
  have hb' (r) (h : r ∈ Ici 0) : d r ≤ e r * f r := by
    have h₁ := P.chord_derivative ha hl hf hρ hr hρa h y z
    have h₂ := P.chord_derivative ha hl hf hρ hr hρa h z y
    rw [← neg_sub (P.X r y.val) (P.X r z.val),inner_neg_left,norm_neg] at h₂
    simp only [d,e,f,inner_sub_right,div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0 < 2*a*ρ)).mpr
    linarith only [h₁,h₂]
  let q := fun r => Real.exp (-g r) * f r
  let q' := fun r => Real.exp (-g r) * (d r - e r * f r)
  have hq (r) (h : r ∈ Ici 0) : HasDerivAt q (q' r) r := by
    apply ((he r h).neg.exp.mul (hd r h)).congr_deriv
    simp only [q',Pi.neg_apply]
    ring
  have hm : AntitoneOn q (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f':=q') (convex_Ici _)
      (fun r h => (hq r h).continuousAt.continuousWithinAt)
      (fun r h => (hq r (interior_subset h)).hasDerivWithinAt)
      (fun r h => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (hb' r (interior_subset h))))
  have h₀ : Real.exp (-g 0) ≤ 1 := Real.exp_le_one_iff.mpr (by unfold g; simp; positivity)
  have h₁ : g t ≤ 2*b^2 / (2*a*ρ) := by
    rw [two_mul]
    exact div_le_div_of_nonneg_right (add_le_add
      (pow_le_pow_left₀ (norm_nonneg _) (hb _ ht _) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hb _ ht _) 2)) (by positivity)
  have h₂ : q t ≤ f 0 :=
    (hm (show (0:ℝ) ∈ Ici 0 from le_rfl) ht ht).trans (mul_le_of_le_one_left (sq_nonneg _) h₀)
  unfold q at h₂
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at h₂
  exact h₂.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h₁) (sq_nonneg _))

theorem chord_bound :
    ∃ C : ℝ, ∀ t ∈ Ici 0, ∀ y z : Directions n,
      ‖P.X t y.val - P.X t z.val‖^2 ≤ C * ‖P.X 0 y.val - P.X 0 z.val‖^2 := by
  let δ := min ρ a
  have hr' (t) (ht : t ∈ Ici 0) (w : Directions n) :
      ∃ r, PrincipalRadii (fun x => u t x.val) w r ∧ ∀ i, δ ≤ r i := by
    obtain ⟨r,h,h'⟩ := hr _ ht w
    exact ⟨r,h,fun i => (min_le_left _ _).trans (h' i)⟩
  exact ⟨_,fun _ ht => P.chord_aux ha hl hb hf (lt_min hρ ha) hr' (min_le_right _ _) ht⟩

theorem uniform_convergence :
    ∃ Y : Directions n → Ambient n, Continuous Y ∧ Function.Injective Y ∧
      TendstoUniformly (fun t (y : Directions n) => P.X t y.val) Y atTop := by
  choose Y hY using P.convergence ha hl hb hf
  obtain ⟨C,hC⟩ := P.chord_bound ha hl hb hf hρ hr
  have hu : TendstoUniformly (fun t (y : Directions n) => P.X t y.val) Y atTop := by
    rw [← tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace,
      Metric.tendstoLocallyUniformly_iff]
    intro ε hε y
    have h₀ : (0:ℝ) ∈ Ici 0 := le_rfl
    let V := {z : Directions n | C * ‖P.X 0 y.val - P.X 0 z.val‖^2 < (ε/3)^2}
    have hv : V ∈ 𝓝 y := by
      have hh : ContinuousAt (fun z : Directions n => C * ‖P.X 0 y.val - P.X 0 z.val‖^2) y :=
        (continuous_const.mul ((continuous_const.sub (P.continuousAtTime h₀)).norm.pow 2)).continuousAt
      exact hh.eventually (gt_mem_nhds (by simp; positivity : C * ‖P.X 0 y.val - P.X 0 y.val‖^2 <
        (ε/3)^2))
    refine ⟨V,hv,?_⟩
    filter_upwards [eventually_ge_atTop (0:ℝ),(Metric.tendsto_nhds.mp (hY y)) (ε/3)
      (by positivity)] with t ht ht' z hz
    have hlim : ‖Y y - Y z‖^2 ≤ C * ‖P.X 0 y.val - P.X 0 z.val‖^2 :=
      le_of_tendsto (((hY y).sub (hY z)).norm.pow 2)
        ((eventually_ge_atTop (0:ℝ)).mono fun r hr => hC r hr y z)
    have h₁ : dist (Y y) (Y z) < ε/3 := by
      rw [dist_eq_norm]
      exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp (hlim.trans_lt hz)
    have h₂ : dist (P.X t y.val) (P.X t z.val) < ε/3 := by
      rw [dist_eq_norm]
      exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp ((hC t ht y z).trans_lt hz)
    exact (dist_triangle _ (Y y) _).trans_lt
      (by linarith only [dist_triangle (Y y) (P.X t y.val) (P.X t z.val),h₁,h₂,ht',
        dist_comm (Y z) (Y y),dist_comm (Y y) (P.X t y.val)])
  have h₀ : (0:ℝ) ∈ Ici 0 := le_rfl
  refine ⟨Y,hu.continuous (((eventually_ge_atTop (0:ℝ)).mono
    fun t ht => P.continuousAtTime ht).frequently),?_,hu⟩
  intro y z he
  have hh : ‖P.X 0 y.val - P.X 0 z.val‖^2 ≤ ‖Y y - Y z‖^2 :=
    ge_of_tendsto (((hY y).sub (hY z)).norm.pow 2)
      ((eventually_ge_atTop (0:ℝ)).mono fun _ ht => P.expand hf y z h₀ ht ht)
  rw [he,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hh
  apply P.embedded 0 h₀
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))))

end NormalMotion

end ParabolicCurvature.Analysis
