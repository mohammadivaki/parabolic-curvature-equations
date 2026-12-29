import ParabolicCurvature.SpectralFourierDefs

noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff FourierTransform SchwartzMap RealInnerProductSpace
namespace ParabolicCurvature.Invariants
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000

variable {n : ℕ}

theorem wave_real (x : Fin n → ℝ) (v : V n) :
    wave v (embed x) =
      Complex.exp (↑(2 * Real.pi * ⟪v, (EuclideanSpace.equiv (Fin n) ℝ).symm x⟫) * Complex.I) := by
  simp [wave,embed,PiLp.inner_apply,mul_comm]

theorem wave_integrable (x : Fin n → ℝ) (f : 𝓢(V n, ℂ)) :
    Integrable (fun v => wave v (embed x) * f v) := by
  refine f.integrable.norm.mono' ?_ (Eventually.of_forall fun v => ?_)
  · simp_rw [wave_real]
    apply Continuous.aestronglyMeasurable
    have := f.continuous
    fun_prop
  rw [norm_mul,wave_real,Complex.norm_exp]
  simp

theorem inversion (H : (Fin n → ℝ) → ℝ) (hs : ContDiff ℝ ∞ H) (hc : HasCompactSupport H) :
    ∃ f : 𝓢(V n, ℂ), ∀ x : Fin n → ℝ,
      Tendsto (fun i ↦ trunc f i (embed x)) atTop (𝓝 (H x : ℂ)) := by
  let L := EuclideanSpace.equiv (Fin n) ℝ
  let g : V n → ℂ := Complex.ofRealCLM ∘ H ∘ L
  have hg : HasCompactSupport g := (hc.comp_homeomorph L.toHomeomorph).comp_left
    (map_zero Complex.ofRealCLM)
  have hg' : ContDiff ℝ ∞ g :=
    Complex.ofRealCLM.contDiff.comp (hs.comp L.contDiff)
  let a := hg.toSchwartzMap hg'
  let f : 𝓢(V n, ℂ) := 𝓕 a
  refine ⟨f,fun x => ?_⟩
  let B := fun i : ℕ => closedBall (0 : V n) (i:ℝ)
  have hm : Monotone B := fun _ _ h => closedBall_subset_closedBall (by exact_mod_cast h)
  have ht := tendsto_setIntegral_of_monotone (fun i => measurableSet_closedBall) hm
    ((wave_integrable x f).integrableOn)
  have he : (∫ v, wave v (embed x) * f v) = (H x : ℂ) := by
    have ha : 𝓕⁻ f = a := FourierTransform.fourierInv_fourier_eq a
    have hh := congrArg (fun k : 𝓢(V n,ℂ) => (k : V n → ℂ) (L.symm x)) ha
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at hh
    simp_rw [wave_real]
    simpa [L,a,g,smul_eq_mul] using! hh
  rw [show (⋃ i, B i) = univ from iUnion_closedBall_nat _,setIntegral_univ,he] at ht
  exact ht

end ParabolicCurvature.Invariants
