import ParabolicCurvature.SpectralTail
import ParabolicCurvature.SpectralApprox
import ParabolicCurvature.SpectralInversion
import ParabolicCurvature.SpectralNear

/-! # Symmetrizing the polynomial approximants of truncated Fourier integrals -/

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace ParabolicCurvature.Invariants

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000


open MeasureTheory MvPolynomial
open scoped FourierTransform SchwartzMap

variable {n : ℕ}

theorem symmetrize (p : MvPolynomial (Fin n) ℂ) :
    ∃ q : MvPolynomial (Fin n) ℂ, ∀ x : Fin n → ℂ,
      eval (elem x) q = ∑ σ : Equiv.Perm (Fin n), eval (x ∘ σ) p := by
  let r := ∑ σ : Equiv.Perm (Fin n), rename σ p
  have he (x : Fin n → ℂ) : eval x r = ∑ σ : Equiv.Perm (Fin n), eval (x ∘ σ) p := by
    simp [r,eval_rename]
  have hr (x : Fin n → ℂ) (τ : Equiv.Perm (Fin n)) : eval (x ∘ τ) r = eval x r := by
    rw [he,he]
    exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ ↦ eval (x ∘ σ) p)
  obtain ⟨q,hq⟩ := poly_factor hr
  exact ⟨q,fun x ↦ (hq _).trans (he x)⟩

def err (i : ℕ) := (1/2:ℝ)^i

theorem err_pos (i : ℕ) : 0 < err i := by unfold err; positivity

theorem err_summable (k : ℕ) : Summable (fun i : ℕ ↦ ((i:ℝ)+1)^k * err i) := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one k
    (r:=(1/2:ℝ)) (by norm_num)
  have he := (summable_nat_add_iff 1).mpr hs
  apply (he.mul_left 2).congr
  intro i
  simp only [Nat.cast_add,Nat.cast_one,pow_succ,err]
  ring

theorem perm_bound {x : Fin n → ℂ} {R : ℝ} (hx : ‖x‖ ≤ R) (σ : Equiv.Perm (Fin n)) :
    ‖x ∘ σ‖ ≤ R :=
  (pi_norm_le_iff_of_nonneg ((norm_nonneg x).trans hx)).mpr fun j ↦
    (norm_le_pi_norm x (σ j)).trans hx

theorem tendsto_approx {u v : ℕ → ℂ} {w : ℂ} (ht : Tendsto v atTop (𝓝 w))
    (h : ∀ i, ‖u i - v i‖ ≤ err i) : Tendsto u atTop (𝓝 w) := by
  have hh : Tendsto (fun i ↦ u i - v i) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto err atTop (𝓝 0) from
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      (fun _ ↦ norm_nonneg _) h
  simpa only [zero_add,sub_add_cancel] using hh.add ht

abbrev count (n : ℕ) := Fintype.card (Equiv.Perm (Fin n))

theorem estimate {H : (Fin n → ℝ) → ℝ} {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (hp : ∀ x, ∀ σ : Equiv.Perm (Fin n), H (x ∘ σ) = H x)
    {f : 𝓢(V n, ℂ)} (ht : ∀ x : Fin n → ℝ,
      Tendsto (fun i ↦ trunc f i (embed x)) atTop (𝓝 (H x : ℂ))) :
    ∃ g : (Fin n → ℂ) → ℂ, ContDiff ℝ ∞ g ∧
      ∀ x ∈ K, g (elem (embed x)) = (count n : ℂ) * H x := by
  obtain ⟨R,hr,hu⟩ := neighborhoods K hK
  obtain ⟨b,hb,hs,he⟩ := tail f hr
  choose p h₁ using fun i ↦ approx f f.continuous i hr (err_pos i)
  choose q h₂ using fun i ↦ symmetrize (p i)
  let S := (elem ∘ embed) '' K
  let a (i : ℕ) := (count n : ℝ) * (2 * err i + b i)
  have h₃ (i : ℕ) : 0 ≤ a i :=
    mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by norm_num) (err_pos i).le) (hb i))
  have h₄ (k : ℕ) : Summable (fun i : ℕ ↦ ((i:ℝ)+1)^k * a i) := by
    apply ((((err_summable k).mul_left 2).add (hs k)).mul_left (count n : ℝ)).congr
    intro i
    unfold a
    ring
  have h₅ (i : ℕ) (z : Fin n → ℂ) (hz : z ∈ S) (u : Fin n → ℂ)
      (hu' : u ∈ ball z (4*radius n i)) : ‖eval u (q (i+1)) - eval u (q i)‖ ≤ a i := by
    obtain ⟨x,hx,rfl⟩ := hz
    obtain ⟨y,rfl⟩ := elem_surj u
    obtain ⟨hy,hj⟩ := hu i x hx y (mem_ball.mp hu')
    rw [h₂,h₂,← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (2*err i+b i) ?_).trans_eq
      (by simp [a,count,nsmul_eq_mul,mul_add])
    intro σ _
    have hv := perm_bound hy σ
    have hc := dist_triangle4 (eval (y ∘ σ) (p (i+1))) (trunc f (i+1) (y ∘ σ))
      (trunc f i (y ∘ σ)) (eval (y ∘ σ) (p i))
    rw [dist_comm (trunc f i (y ∘ σ))] at hc
    simp only [dist_eq_norm] at hc
    have hd : err (i+1) ≤ err i := by
      unfold err
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ i)
    linarith [h₁ (i+1) _ hv,h₁ i _ hv,he i (y ∘ σ) (fun j ↦ hj (σ j))]
  obtain ⟨g,hg,h₆⟩ := extend (d:=n) (s:=S) (fun i ↦ poly_smooth (q i)) h₃ h₄ h₅
  refine ⟨g,hg,fun x hx ↦ h₆ _ ⟨x,hx,rfl⟩ _ ?_⟩
  have hx' : ‖embed x‖ ≤ R :=
    (hu 0 x hx (embed x) (by rw [dist_self]; exact mul_pos (by norm_num) (radius_pos n 0))).1
  have hc (σ : Equiv.Perm (Fin n)) (_ : σ ∈ Finset.univ) :
      Tendsto (fun i ↦ eval (embed x ∘ σ) (p i)) atTop (𝓝 (H x : ℂ)) := by
    have hv := ht (x ∘ σ)
    rw [hp x σ] at hv
    exact tendsto_approx hv fun i ↦ h₁ i _ (perm_bound hx' σ)
  change Tendsto (fun i ↦ eval (elem (embed x)) (q i)) atTop _
  simp_rw [h₂]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,count] using
    tendsto_finsetSum Finset.univ hc

end ParabolicCurvature.Invariants
