module

public import ParabolicCurvature.Analysis.Ellipticity

/-! # The short-time problem for a smooth function of the full spherical jet -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime

namespace ParabolicCurvature.Analysis

variable {α : ℝ≥0} {T : ℝ} {n : ℕ} {l M : ℝ} {hT : 0 < T}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite


def product : Round n α T →L[ℝ] Jets n α T →L[ℝ] Jets n α T :=
  (ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂

theorem product_apply (a : Round n α T) (u : Jets n α T) (p) :
    product a u p = a p • u p := by
  rw [product,ContinuousLinearMap.compHolder₂_apply]
  rfl

theorem product_norm (a : Round n α T) (u : Jets n α T) :
    ‖product a u‖ ≤ ‖a‖ * ‖u‖ := by
  refine ((ContinuousLinearMap.lsmul ℝ ℝ).norm_compHolder₂_apply_le a u).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_right ContinuousLinearMap.opNorm_lsmul_le
    (norm_nonneg a)).trans_eq (one_mul _)


theorem seed_small {f : Ambient n → ℝ} {ε : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1) (hε : 0 < ε) (hf : Newton.Smooth f) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ T : ℝ, 0 < T → T ≤ τ →
      ∃ b : Jets n α T, ‖b‖ ≤ ε ∧
        ∀ x : Directions n, ∀ t : Icc (0:ℝ) T, b (slabMk x t) =
          delta (fun y => (t:ℝ) * f y) x.val := by
  obtain ⟨A,_,ha⟩ := static_smooth hα hα₁ (delta_cd hf)
  obtain ⟨τ,hτ,hτ₁,he⟩ := short_scale A hε
  refine ⟨τ,hτ,fun T hT ht => ?_⟩
  obtain ⟨V,hV,hv⟩ := time_field n hα hα₁ hT (ht.trans hτ₁)
  obtain ⟨F,hF,hf'⟩ := ha T
  refine ⟨product V F, (product_norm V F).trans ((mul_le_mul hv hf' (norm_nonneg _)
      (by positivity)).trans (he T hT ht)),fun x t => ?_⟩
  rw [product_apply,hV,hF,space_slabMk,time_slabMk,delta_smul ((hf x).of_le (by simp))]

def rate (G : Point n → ℝ) (s : Ambient n → ℝ) (x : Ambient n) :=
  fderiv ℝ G (data s x)

def speed (G : Point n → ℝ) (s : Ambient n → ℝ) (x : Ambient n) := G (data s x)

variable {s : Ambient n → ℝ} {G : Point n → ℝ} {U : Set (Point n)}

structure Problem (α : ℝ≥0) (T : ℝ) (G : Point n → ℝ) (U : Set (Point n)) (s : Ambient n → ℝ) where
  exponent : 0 < α
  exponent_lt : α < 1
  smoothRate : SmoothRate (rate G s)
  elliptic : Elliptic (rate G s)
  smooth : Newton.Smooth s
  speed_cd : Newton.Smooth (speed G s)
  time : 0 < T
  time_le : T ≤ 1
  R : ℝ
  K : ℝ
  L : ℝ
  ε : ℝ
  Z : Jets n α T
  W : Response n α T
  P : Jets n α T → Round n α T
  b : Jets n α T
  initial : ∀ p, Z p = data s p.val.space.val
  solve : LinearSolves (rate G s) W
  frozen : Contraction.Frozen P Z W K L
  scales : Contraction.Scales K L R ε
  seed_bound : ‖b‖ ≤ ε
  seed_value : ∀ x : Directions n, ∀ t : Icc (0:ℝ) T, b (slabMk x t) =
    delta (fun y => (t:ℝ) * speed G s y) x.val
  pointwise : ∀ Y Z : Jets n α T, ∀ p q, Y p = Z q → P Y p = P Z q
  inside : ∀ Y ∈ closedBall Z R, ∀ q, Y q ∈ U ∧ P Y q = G (Y q)
  derivative : ∀ Y : Jets n α T, ∀ q,
    fderiv ℝ P Z Y q = rate G s q.val.space.val (Y q)

theorem short_problem (hα : 0 < α) (hα₁ : α < 1)
    (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ G U)
    (hs : Newton.Smooth s) (hi : ∀ x : Directions n, data s x.val ∈ U)
    (he : Elliptic (rate G s)) :
    ∃ T : ℝ, 0 < T ∧ Nonempty (Problem α T G U s) := by
  have h (x : Directions n) : ContDiffAt ℝ ∞ G (data s x.val) :=
    hg.contDiffAt (ho.mem_nhds (hi x))
  have hd : SmoothRate (rate G s) :=
    fun x => ((h x).fderiv_right (m:=∞) (by simp)).comp x.val (data_cd hs x)
  have hf : Newton.Smooth (speed G s) :=
    fun x => (h x).comp x.val (data_cd hs x)
  let A := Set.range (fun x : Directions n => data s x.val)
  have hA : IsCompact A := isCompact_range (continuous_iff_continuousAt.mpr fun x =>
    (data_cd hs x).continuousAt.comp (f:=Subtype.val) continuous_subtypeVal.continuousAt)
  obtain ⟨r,hr,hU⟩ := hA.exists_cthickening_subset_open ho (Set.range_subset_iff.mpr hi)
  obtain ⟨F,hF,hc,hg'⟩ := extend_smooth G (hA.cthickening (r:=r)) ho hU hg
  obtain ⟨M,hM,ht⟩ := static_smooth hα hα₁.le (data_cd hs)
  obtain ⟨τ,K,hτ,hK,hW⟩ := linear_solver hd he hα hα₁
  obtain ⟨L,hL,hP⟩ := post_exists hF hc hM.le
  obtain ⟨R,ε,hR,hε,hsc⟩ := Contraction.scales_exist hK hL hr
  obtain ⟨d,hD,hb⟩ := seed_small hα hα₁.le hε hf
  let T := min τ (min d 1)
  have hT : 0 < T := lt_min hτ (lt_min hD one_pos)
  obtain ⟨Z,hz,hZ⟩ := ht T
  obtain ⟨W,hw,hsolve⟩ := hW hT (min_le_left _ _)
  obtain ⟨P,hp⟩ := hP α (Cyl (Directions n) T) inferInstance
  obtain ⟨b,hbe,hb'⟩ := hb T hT ((min_le_right _ _).trans (min_le_left _ _))
  have hz' (p) : Z p ∈ A := ⟨p.val.space,(hz p).symm⟩
  refine ⟨T,hT,⟨⟨hα,hα₁,hd,he,hs,hf,hT,(min_le_right _ _).trans (min_le_right _ _),R,K,L,ε,Z,W,P,b,hz,hsolve,hp.frozen hw hZ,hsc,hbe,hb',?_,?_,?_⟩⟩⟩
  · intro Y Z p q h
    rw [hp.value,hp.value,h]
  · intro Y hy q
    rw [mem_closedBall,dist_eq_norm] at hy
    have hh : Y q ∈ cthickening r A := by
      apply mem_cthickening_of_dist_le _ _ _ _ (hz' q)
      rw [dist_eq_norm,← HolderSpace.sub_apply]
      exact ((Y-Z).norm_apply_le _).trans (hy.trans hR)
    exact ⟨hU hh,(hp.value _ _).trans (hg' _ hh).self_of_nhds⟩
  · intro Y q
    rw [hp.rate,(hg' _ (self_subset_cthickening A (hz' q))).fderiv_eq,hz]
    rfl

end ParabolicCurvature.Analysis
