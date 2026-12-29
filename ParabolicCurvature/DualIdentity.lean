import ParabolicCurvature.DualOperator

/-! # The value of the dual flow on the compact family of jets -/

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ChristoffelMinkowski.Short (Endomorphism)
open InnerProductSpace

namespace ParabolicCurvature.Analysis.Polar
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 180000

variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {z : Point n}

variable {m : CurvedLaw} {w d χ : ℝ → ℝ} {J : Set ℝ} {f : Point n → ℝ}
open Short (projection)

variable {a b ℓ L : ℝ} {κ : Fin n → ℝ} {x : Directions n} {p : Ambient n}
    {σ w₀ v s h : ℝ} {y : Ambient n} {A : Endomorphism n} {e : Fin n → Ambient n}

theorem response_tangent (hp : p ∈ Tangent x) {k : Ambient n} (hk : k ∈ Tangent x) :
    responseMap σ w₀ v s h x.val y p A k = inverseShape σ w₀ v s h x.val y p A k := by
  rw [response_apply,projection_self (unfactor_tangent _ _ _ hp hk),inverseShape_apply]

theorem same_shape (hF : Assumption31i F) (he : Newton.Frame x.val e) (hκ : κ ∈ gammaPlus n)
    (U V : Endomorphism n)
    (ht : ∀ k ∈ Tangent x, U k = V k)
    (hz : ((x.val,1,V),0) ∈ rootDomain n)
    (hc : compression ((x.val,1,V),0) e = Matrix.diagonal (fun i => (κ i)⁻¹)) :
    let S : Point n := ((x.val,1,U),0)
    S ∈ rootDomain n ∧ evalShape (inverseCurvature F) S = (F κ)⁻¹ := by
  intro S
  have hh : S ∈ rootDomain n := by
    refine ⟨hz.1,one_pos,fun k hk => ?_⟩
    have hkt : k.val ∈ Tangent x := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hk
    change 0 < ⟪k.val,U k.val⟫
    rw [ht _ hkt]
    exact hz.2.2 k hk
  have hn : unitNormal S = x.val := by
    change ‖x.val‖⁻¹ • x.val = x.val
    rw [unit_norm,inv_one,one_smul]
  have hte (i) : e i ∈ Tangent x := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (he.normal i)
  refine ⟨hh,dual_curvature_value hF hh hκ (e:=e) (by rwa [hn]) ?_⟩
  rw [← hc]
  ext i j
  simp only [S,compression,Matrix.of_apply,ht _ (hte i),ht _ (hte j)]

theorem response_value (hF : Assumption31i F) (hp : p ∈ Tangent x)
    (he : Newton.Frame x.val e) (hκ : κ ∈ gammaPlus n)
    (hz : inverseShapeJet σ w₀ v s h x.val y p A ∈ rootDomain n)
    (hc : compression (inverseShapeJet σ w₀ v s h x.val y p A) e =
      Matrix.diagonal (fun i => (κ i)⁻¹)) :
    let S := responseJet σ w₀ v s h x.val y p A
    S ∈ rootDomain n ∧ evalShape (inverseCurvature F) S = (F κ)⁻¹ :=
  same_shape hF he hκ (responseMap σ w₀ v s h x.val y p A)
    (inverseShape σ w₀ v s h x.val y p A) (fun _ hk => response_tangent hp hk) hz hc

theorem match_response (hF : Assumption31i F) (hp : p ∈ Tangent x)
    (he : Newton.Frame x.val e) (hκ : κ ∈ gammaPlus n)
    (hz : inverseShapeJet m.σ w₀ v s h x.val y p A ∈ rootDomain n)
    (hc : compression (inverseShapeJet m.σ w₀ v s h x.val y p A) e =
      Matrix.diagonal (fun i => (κ i)⁻¹))
    (hf : z ∈ pullBase m w d χ J n)
    (r : ℝ) (hw : w r = w₀)
    (hZ : pull m w χ z = ((x.val,r,0),p))
    (hv : tilt m w (pull m w χ z) = v)
    (hy : unitNormal z = y)
    (hY : ‖Y z‖⁻¹ = h) (hs : z.1.2.1 = s) (hA : z.1.2.2 = A) :
    z ∈ dualDomain m w d χ J n ∧ dualSpeed F m w χ f z =
      s / (h * w₀ ^ 2) * v * ((F κ)⁻¹ - (f ((x.val,r,0),p))⁻¹) := by
  obtain ⟨hb,heval⟩ := response_value hF hp he hκ hz hc
  have heq : dualShape m w χ z = responseJet m.σ w₀ v s h x.val y p A := by
    dsimp only [dualShape]
    rw [hv,hZ,hY,hy,hs,hA]
    dsimp only
    rw [hw]
  refine ⟨⟨hf,by rw [heq]; exact hb⟩,?_⟩
  rw [dualSpeed,heq,heval]
  dsimp only [multiplier]
  rw [hv,hZ,hY,hs]
  dsimp only
  rw [hw]

open JetParameters

theorem dual_evaluate (hF : Assumption31i F) (W : Warping w d J) (hi : Icc a b ⊆ J)
    (hχ : ∀ r ∈ J, χ (ratio w d r) = r ∧ ContDiffAt ℝ ∞ χ (ratio w d r))
    (hℓ : 0 < ℓ) (f : Point n → ℝ) (u : JetParameters m w n a b ℓ L)
    (κ : Fin n → ℝ) (hκ : κ ∈ gammaPlus n) :
    dual d (u,κ) ∈ dualDomain m w d χ J n ∧ dualSpeed F m w χ f (dual d (u,κ)) =
      u.dualHeight d / (u.supportHeight d * w u.height ^ 2) * u.angle *
        ((F κ)⁻¹ - (f ((u.direction.val,u.height,0),u.gradient))⁻¹) :=
  match_response hF u.gradient_mem u.principal_frame hκ
    (u.inverseShape_dual_mem W hi hℓ hκ) (u.inverseShape_dual W hi hℓ κ)
    (u.dual_pullBase W hi hχ hℓ κ) u.height rfl (u.pull_dual W hi hχ κ)
    (u.pull_dual_tilt W hi hχ hℓ κ) (u.unitNormal_dual W hi κ) (u.h_dual W hi κ) rfl rfl

end ParabolicCurvature.Analysis.Polar
