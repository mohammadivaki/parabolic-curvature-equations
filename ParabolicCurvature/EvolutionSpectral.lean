import ParabolicCurvature.EvolutionOperator

/-! # The differential of a curvature function in a principal frame -/
noncomputable section
open Filter Topology
open scoped ContDiff

namespace ParabolicCurvature.Evolution

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

namespace Curvature

def axis (i j : Fin n) : Mat n :=
  fun l k => if i = l ∧ j = k then 1 else 0

def reflect (i : Fin n) (X : Mat n) : Mat n :=
  fun l k => (if i = l then (-1:ℝ) else 1) * (if i = k then (-1:ℝ) else 1) * X l k

variable {F : Mat n → ℝ} {M : Mat n}

def ReflectionInvariant (F : Mat n → ℝ) (M : Mat n) :=
  ∀ i, ∀ᶠ X in 𝓝 M, F (reflect i X) = F X

private theorem flip_axis {i j : Fin n} (hij : i ≠ j)
    (hd : ∀ l k, l ≠ k → M l k = 0) (t : ℝ) :
    reflect i (M + t • axis i j) = M + t • (-axis i j) := by
  funext l k
  by_cases hl : i = l
  · subst l
    by_cases hk : i = k
    · subst k; simp [reflect,axis,Ne.symm hij]
    · simp [reflect,axis,hd _ _ hk,hk]; split <;> simp
  · by_cases hk : i = k
    · subst k; simp [reflect,axis,hd _ _ (Ne.symm hl),hl]
    · simp [reflect,axis,hl,hk]

private theorem matrix_units (X : Mat n) :
    (∑ i, ∑ j, X i j • axis i j) = X := by
  funext i j
  simp [Finset.sum_apply,axis,mul_ite,ite_and]

theorem off_diagonal (hf : DifferentiableAt ℝ F M) (hs : ReflectionInvariant F M)
    (hd : ∀ l k, l ≠ k → M l k = 0) {i j : Fin n} (hij : i ≠ j) :
    D (axis i j) F M = 0 := by
  have hh (Z : Mat n) :
      HasDerivAt (fun t : ℝ => F (M + t • Z)) (D Z F M) 0 := by
    have hg := ((hasDerivAt_id' (0:ℝ)).smul_const Z).const_add M
    rw [one_smul] at hg
    exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hg (by simp)
  have he : (fun t : ℝ => F (M + t • (-axis i j))) =ᶠ[𝓝 0]
      fun t => F (M + t • axis i j) := by
    have hc : ContinuousAt (fun t : ℝ => M + t • axis i j) 0 := by fun_prop
    have hn : Tendsto (fun t : ℝ => M + t • axis i j) (𝓝 0) (𝓝 M) := by
      simpa only [zero_smul,add_zero] using hc.tendsto
    filter_upwards [hn.eventually (hs i)] with t ht
    simpa only [flip_axis hij hd] using ht
  have ht := (hh (-axis i j)).unique ((hh (axis i j)).congr_of_eventuallyEq he)
  unfold D at ht ⊢
  rw [map_neg] at ht
  linarith

theorem differential (hf : DifferentiableAt ℝ F M) (hs : ReflectionInvariant F M)
    (hd : ∀ l k, l ≠ k → M l k = 0) (Y : Mat n) :
    D Y F M = ∑ i, D (axis i i) F M * Y i i := by
  have he : fderiv ℝ F M Y = fderiv ℝ F M (∑ i, ∑ j, Y i j • axis i j) := by rw [matrix_units]
  simp only [map_sum,map_smul,smul_eq_mul] at he
  rw [D,he]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [mul_comm]; rfl
  · intro j _ hj
    rw [show fderiv ℝ F M (axis i j) = 0 from off_diagonal hf hs hd hj.symm,mul_zero]
  · simp

/-- Constructor requiring invariance under orthogonal coordinate reflections. -/
def ofReflection {c : Chart n U V} (h : c.Frame) (F : Mat n → ℝ) (Φ : ℝ → ℝ)
    (hf : ContDiffAt ℝ ∞ F (field c.A c.z))
    (hΦ : ContDiffAt ℝ ∞ Φ (F (field c.A c.z)))
    (hs : ReflectionInvariant F (field c.A c.z))
    (hh : ∀ᶠ t in 𝓝 (1:ℝ), F (t • field c.A c.z) = t * F (field c.A c.z)) :
    Curvature c where
  F := F
  Φ := Φ
  w i := D (axis i i) F (field c.A c.z)
  smooth := hf
  outer := hΦ
  homogeneous := hh
  diagonal := differential (diff hf) hs fun i j hij => by
    simp [field,h.principal,Chart.δ,hij]

end Curvature

end ParabolicCurvature.Evolution
