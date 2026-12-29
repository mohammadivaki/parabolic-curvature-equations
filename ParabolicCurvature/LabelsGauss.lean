module

public import ParabolicCurvature.Labels
public import ChristoffelMinkowski.UniformDerivatives
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! # Smooth convergence of the inverse Gauss maps

The inverse Gauss map is linear in the support and its first
derivatives. Apply the uniform derivative estimates to the difference
of two support functions divided by its finite order bound. -/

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


open InnerProductSpace

private def UnitJets (n m : ℕ) :=
  {v : Ambient n → ℝ // Newton.Smooth v ∧
    ∀ j ≤ m+1, ∀ x ∈ sphere (0 : Ambient n) 1, ‖iteratedFDeriv ℝ j v x‖ ≤ 1}

private theorem normalized_bound (n m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ v : UnitJets n m, ∀ x ∈ sphere (0 : Ambient n) 1,
      ‖iteratedFDeriv ℝ m (inverseGauss v.val) x‖ ≤ C := by
  let S := sphere (0 : Ambient n) 1
  let Q := fun p : Ambient n × ℝ × (Ambient n →L[ℝ] ℝ) =>
    p.2.1 • p.1 + ((toDual ℝ (Ambient n)).symm p.2.2 - p.2.2 p.1 • p.1)
  have hQ : ContDiff ℝ ∞ Q := by
    let L := (toDual ℝ (Ambient n)).symm.toContinuousLinearEquiv
    exact (contDiff_snd.fst.smul contDiff_fst).add
      ((L.contDiff.comp contDiff_snd.snd).sub
        ((contDiff_snd.snd.clm_apply contDiff_fst).smul contDiff_fst))
  have hs : JetBound S (fun v : UnitJets n m => v.val) (m+1) :=
    ⟨fun v x hx => v.prop.1 ⟨x,hx⟩,fun j hj => ⟨1,fun v => v.prop.2 _ hj⟩⟩
  have hi : JetBound S (fun _ : UnitJets n m => id) m :=
    JetBound.fixed (isCompact_sphere _ _) Subset.rfl (fun _ _ => contDiffAt_id)
  have hg : JetBound S (fun v : UnitJets n m => inverseGauss v.val) m :=
    (hi.pair ((hs.mono (Nat.le_succ m)).pair hs.derivative)).smooth_comp hQ
  obtain ⟨C,hC,h⟩ := hg.uniform
  exact ⟨C,hC,h _ le_rfl⟩

private theorem inverseGauss_smooth {v : Ambient n → ℝ} (h : Newton.Smooth v)
    (x : Directions n) : ContDiffAt ℝ ∞ (inverseGauss v) x.val := by
  let L := (toDual ℝ (Ambient n)).symm.toContinuousLinearEquiv
  have hd := (h x).fderiv_right (m:=∞) (by simp)
  exact ((h x).smul contDiffAt_id).add
    ((L.contDiff.contDiffAt.comp _ hd).sub ((hd.clm_apply contDiffAt_id).smul contDiffAt_id))

private theorem inverseGauss_linear {v w : Ambient n → ℝ}
    (hv : Newton.Smooth v) (hw : Newton.Smooth w) (a : ℝ) (x : Directions n) :
    inverseGauss (a • (v - w)) =ᶠ[𝓝 x.val] a • (inverseGauss v - inverseGauss w) := by
  filter_upwards [((hv x).of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)).eventually (by simp),
    ((hw x).of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)).eventually (by simp)] with z hz hz'
  have h₁ := hz.differentiableAt one_ne_zero
  have h₂ := hz'.differentiableAt one_ne_zero
  have e (A B : Ambient n →L[ℝ] ℝ) : (a • (A-B)) z = a * (A z - B z) := rfl
  simp only [inverseGauss,Pi.smul_apply,Pi.sub_apply,fderiv_const_smul (h₁.sub h₂),
    fderiv_sub h₁ h₂,map_smul,map_sub,e,
    smul_eq_mul]
  module

theorem Converges.inverse_gauss {v : Ambient n → ℝ} (h : Converges u v)
    (hs : ∀ t ∈ Ici 0, Newton.Smooth (u t)) (hv : Newton.Smooth v) (m : ℕ) :
    TendstoUniformlyOn (fun t => iteratedFDeriv ℝ m (G u t))
      (iteratedFDeriv ℝ m (inverseGauss v)) atTop (sphere (0 : Ambient n) 1) := by
  obtain ⟨C,hC,hb⟩ := normalized_bound n m
  have hcp : 0 < C := one_pos.trans_le hC
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ := ε / (2*C)
  have hδ : 0 < δ := by unfold δ; positivity
  have h₀ : ∀ᶠ t in atTop, ∀ j ∈ Iic (m+1), ∀ z ∈ sphere (0 : Ambient n) 1,
      dist (iteratedFDeriv ℝ j v z) (iteratedFDeriv ℝ j (u t) z) < δ :=
    (eventually_all_finite (finite_Iic _)).mpr fun j _ =>
      Metric.tendstoUniformlyOn_iff.mp (h j) _ hδ
  filter_upwards [eventually_ge_atTop (0:ℝ),h₀] with t ht ht'
  have hf := hs t ht
  have hd : Newton.Smooth (δ⁻¹ • (v - u t)) :=
    fun x => contDiffAt_const.smul ((hv x).sub (hf x))
  have he (j) (hj : j ≤ m+1) (z) (hz : z ∈ sphere (0 : Ambient n) 1) :
      ‖iteratedFDeriv ℝ j (δ⁻¹ • (v - u t)) z‖ ≤ 1 := by
    let x : Directions n := ⟨z,hz⟩
    change ‖iteratedFDeriv ℝ j (δ⁻¹ • (v - u t)) x.val‖ ≤ 1
    rw [iteratedFDeriv_const_smul_apply (f:=v-u t) (((hv x).sub (hf x)).of_le (by simp)),
      iteratedFDeriv_sub_apply ((hv x).of_le (by simp)) ((hf x).of_le (by simp)),
      norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ),← dist_eq_norm_sub,
      inv_mul_le_iff₀ hδ,mul_one]
    exact (ht' _ hj _ hz).le
  intro z hz
  let x : Directions n := ⟨z,hz⟩
  have hh := hb ⟨_,hd,he⟩ z hz
  have ha := inverseGauss_smooth hv x
  have hu := inverseGauss_smooth hf x
  change ‖iteratedFDeriv ℝ m (inverseGauss (δ⁻¹ • (v-u t))) x.val‖ ≤ C at hh
  rw [((inverseGauss_linear hv hf δ⁻¹ x).iteratedFDeriv ℝ m).eq_of_nhds,
    iteratedFDeriv_const_smul_apply (f:=inverseGauss v - inverseGauss (u t)) ((ha.sub hu).of_le (by simp)),
    iteratedFDeriv_sub_apply (ha.of_le (by simp)) (hu.of_le (by simp)),
    norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ),← dist_eq_norm_sub,
    inv_mul_le_iff₀ hδ] at hh
  refine hh.trans_lt ?_
  unfold δ
  rw [div_mul_eq_mul_div]
  exact (div_lt_iff₀ (by positivity : 0 < 2*C)).mpr (by nlinarith [mul_pos hε hcp])

end ParabolicCurvature.Analysis
