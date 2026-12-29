import ParabolicCurvature.SpectralNear
import ParabolicCurvature.SpectralLocal
import ParabolicCurvature.SpectralSchwarz
import ParabolicCurvature.DatumExtension

/-! # Global smooth factorization from compact spectral patches -/

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace ParabolicCurvature.Invariants
variable {n : ℕ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000

def CompactFactor (n : ℕ) : Prop :=
  ∀ H : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ H → HasCompactSupport H →
    (∀ x, ∀ σ : Equiv.Perm (Fin n), H (x ∘ σ) = H x) →
    ∀ K : Set (Fin n → ℝ), IsCompact K →
    ∃ g : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, g (elementaryInvariants x) = H x

theorem real_roots_bound {y : Fin n → ℝ} {B : ℝ} (hb : 0 ≤ B)
    (hy : ‖elementaryInvariants y‖ ≤ B) :
    ‖y‖ ≤ 1 + (n+1:ℝ) * B := by
  have he : ‖elem (embed y)‖ ≤ B := by
    rw [elem_embed,pi_norm_le_iff_of_nonneg hb]
    intro i
    simpa [embed] using ((pi_norm_le_iff_of_nonneg hb).mp hy i)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  simpa [embed] using (norm_le_pi_norm (embed y) i).trans (roots_bound hb he)

def values (H : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) : Set ℝ :=
  {r | ∀ x, elementaryInvariants x = z → r = H x}

theorem convex_values (H : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) : Convex ℝ (values H z) := by
  intro r hr s hs a b _ _ hab x hx
  rw [hr x hx,hs x hx,smul_eq_mul,smul_eq_mul,← add_mul,hab,one_mul]

/-- Cut off in coefficient space. The root bound gives compact support
on the space of spectra, including at a multiple root. -/
theorem patch (h : CompactFactor n) (H : (Fin n → ℝ) → ℝ) (hs : ContDiff ℝ ∞ H)
    (hp : ∀ x, ∀ σ : Equiv.Perm (Fin n), H (x ∘ σ) = H x) (z : Fin n → ℝ) :
    ∃ g : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ ∀ᶠ u in 𝓝 z, g u ∈ values H u := by
  let B := ‖z‖ + 2
  have hb : 0 ≤ B := by unfold B; positivity
  let K := closedBall (0 : Fin n → ℝ) (1 + (n+1:ℝ) * B)
  have hk : IsCompact K := isCompact_closedBall _ _
  have bound (y : Fin n → ℝ) (hy : elementaryInvariants y ∈ ball z 2) : y ∈ K := by
    rw [mem_ball,dist_eq_norm] at hy
    simp only [K,mem_closedBall,dist_zero_right]
    apply real_roots_bound hb
    unfold B
    linarith [norm_sub_norm_le (elementaryInvariants y) z]
  obtain ⟨χ,hχ,_,hw,ho⟩ := exists_contDiff_support_eq_eq_one_iff (n:=⊤)
    (isOpen_ball (x:=z) (ε:=2)) isClosed_closedBall
    (closedBall_subset_ball (show (1:ℝ) < 2 by norm_num))
  let J := fun x => χ (elementaryInvariants x) * H x
  have hj : ContDiff ℝ ∞ J := (hχ.comp ((Elementary.analytic n).of_le (by simp))).mul hs
  have hc : HasCompactSupport J := by
    apply HasCompactSupport.intro hk
    intro x hx
    have hh : χ (elementaryInvariants x) = 0 := Function.notMem_support.mp (by
      rw [hw]; exact mt (bound x) hx)
    simp [J,hh]
  have hi (x) (σ : Equiv.Perm (Fin n)) : J (x ∘ σ) = J x := by
    simp only [J,Elementary.invariant,hp]
  obtain ⟨g,hg,he⟩ := h J hj hc hi K hk
  refine ⟨g,hg,?_⟩
  filter_upwards [ball_mem_nhds z (show (0:ℝ) < 1 by norm_num)] with u hu
  intro x hx
  subst u
  rw [he x (bound x (ball_subset_ball (by norm_num : (1:ℝ) ≤ 2) hu))]
  unfold J
  rw [(ho _).mp (ball_subset_closedBall hu),one_mul]

theorem global_factor (h : CompactFactor n) : SchwarzFactorization n := by
  intro H hs hp
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local
      (modelWithCornersSelf ℝ (Fin n → ℝ)) (n:=⊤) (convex_values H) (by
    intro z
    obtain ⟨g,hg,he⟩ := patch h H hs hp z
    exact ⟨{u | g u ∈ values H u},he,g,
      contMDiffOn_iff_contDiffOn.mpr hg.contDiffOn,fun _ hu => hu⟩)
  exact ⟨g,contMDiff_iff_contDiff.mp g.contMDiff,fun x => hg _ x rfl⟩

end ParabolicCurvature.Invariants
