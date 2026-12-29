module

public import ParabolicCurvature.ParabolicSign

/-! # Comparison of solutions whose interpolated jets stay in the domain -/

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

open LabelFlow Continuation

variable {G : Point n → ℝ} {Ω : Set (Point n)} {s : Ambient n → ℝ}
    {u v : ℝ → Ambient n → ℝ} {I J : Set ℝ} {R : ℝ}

def betweenData (f g : Ambient n → ℝ) (r : ℝ) (x : Ambient n) :=
  r • (data f x - data g x) + data g x

def Linked (Ω : Set (Point n)) (f g : Ambient n → ℝ) : Prop :=
  ∀ r ∈ Icc (0:ℝ) 1, ∀ x : Directions n, betweenData f g r x.val ∈ Ω

theorem between_base (f g : Ambient n → ℝ) (r : ℝ) (x : Ambient n) :
    (betweenData f g r x).1.1 = x := by
  change r • (x - x) + x = x
  simp

theorem between_rate {f g : Ambient n → ℝ} (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ G Ω)
    (hl : Linked Ω f g) (x : Directions n) :
    ∃ r ∈ Icc (0:ℝ) 1, G (data f x.val) - G (data g x.val) =
      fderiv ℝ G (betweenData f g r x.val) (data f x.val - data g x.val) := by
  let V := data f x.val - data g x.val
  let D := fun r => betweenData f g r x.val
  have hd (r : ℝ) : HasDerivAt D V r := by
    simpa only [one_smul] using! ((hasDerivAt_id' r).smul_const V).add_const (data g x.val)
  have he (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      HasDerivAt (G ∘ D) (fderiv ℝ G (D r) V) r :=
    ((hg.contDiffAt (ho.mem_nhds (hl r hr x))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt r (hd r)
  obtain ⟨r,hr,h⟩ := exists_hasDerivAt_eq_slope (G ∘ D) (fun r => fderiv ℝ G (D r) V)
    zero_lt_one (fun r hr => (he r hr).continuousAt.continuousWithinAt)
    (fun r hr => he r (Ioo_subset_Icc_self hr))
  have h₁ : D 1 = data f x.val := by simp [D,betweenData]
  have h₀ : D 0 = data g x.val := by
    exact (congrArg (· + data g x.val) (zero_smul ℝ V)).trans (zero_add _)
  rw [Function.comp_apply,Function.comp_apply,h₁,h₀,sub_zero,div_one] at h
  exact ⟨r,Ioo_subset_Icc_self hr,h.symm⟩

theorem between_max {f g : Ambient n → ℝ} {a C : ℝ} {x : Directions n}
    (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ G Ω) (he : Parabolic G Ω)
    (hl : Linked Ω f g) (hf : ContDiffAt ℝ 2 f x.val) (hg' : ContDiffAt ℝ 2 g x.val)
    (hC : ∀ r ∈ Icc (0:ℝ) 1, fderiv ℝ G (betweenData f g r x.val) (constantJet x.val) < C)
    (hp : 0 < a * (f x.val - g x.val))
    (hm : ∀ y : Directions n, a * (f y.val - g y.val) ≤ a * (f x.val - g x.val)) :
    a * (G (data f x.val) - G (data g x.val)) < C * (a * (f x.val - g x.val)) := by
  obtain ⟨r,hr,h⟩ := between_rate ho hg hl x
  let D := fun y => fderiv ℝ G (betweenData f g r y)
  have hE : Elliptic D := by
    intro y v hv
    exact he _ (hl r hr y) v (by rw [between_base]; exact hv)
  have hΔ : data f x.val - data g x.val = delta (fun y => f y - g y) x.val := by
    rw [data_eq,data_eq,add_sub_add_left_eq_sub,delta_sub hf hg']
  rw [h,hΔ]
  exact (at_max (a:=a) (u:=x) hE (hf.sub hg') hm).trans_lt
    (mul_lt_mul_of_pos_right (hC r hr) hp)

namespace Flow

theorem dataContinuous (F : Flow G Ω (Icc 0 T) u) :
    Continuous (fun q : Icc (0:ℝ) T × Directions n => data (u q.1) q.2.val) :=
  (mixed_data F.base).joint.continuousOn.comp_continuous
    ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd)) (fun q => ⟨q.1.prop,offZero_dir q.2⟩)

theorem betweenContinuous (F : Flow G Ω (Icc 0 T) u) (H : Flow G Ω (Icc 0 T) v) :
    Continuous (fun q : Icc (0:ℝ) T × Icc (0:ℝ) 1 × Directions n =>
      betweenData (u q.1) (v q.1) q.2.1 q.2.2.val) := by
  have hc : Continuous (fun q : Icc (0:ℝ) T × Icc (0:ℝ) 1 × Directions n => (q.1,q.2.2)) :=
    continuous_fst.prodMk continuous_snd.snd
  exact ((continuous_subtypeVal.comp continuous_snd.fst).smul
    ((F.dataContinuous.comp hc).sub (H.dataContinuous.comp hc))).add (H.dataContinuous.comp hc)

theorem comparison (F : Flow G Ω (Icc 0 T) u) (H : Flow G Ω (Icc 0 T) v)
    (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ G Ω) (he : Parabolic G Ω)
    (hl : ∀ t ∈ Icc 0 T, Linked Ω (u t) (v t)) {a : ℝ}
    (h₀ : ∀ x : Directions n, a * (u 0 x.val - v 0 x.val) ≤ 0)
    (t : Icc (0:ℝ) T) (x : Directions n) : a * (u t x.val - v t x.val) ≤ 0 := by
  obtain ⟨C,hC⟩ := potential ho hg (F.betweenContinuous H)
    (fun q => hl q.1 q.1.prop q.2.1 q.2.1.prop q.2.2)
    (continuous_subtypeVal.comp continuous_snd.snd)
  let w := fun r y => u r y - v r y
  have hw : Continuous (fun q : Directions n × Icc (0:ℝ) T => w q.2 q.1.val) :=
    ((F.dataContinuous.comp continuous_swap).fst.snd.fst).sub
      (H.dataContinuous.comp continuous_swap).fst.snd.fst
  refine signed_maximum (u:=w) (a:=a) (C:=C) hw h₀ ?_ t x
  intro r hr y hp hm
  have hr' := Ioc_subset_Icc_self hr
  refine ⟨_,(F.eqn r hr' y).2.sub (H.eqn r hr' y).2,?_⟩
  exact between_max (a:=a) (x:=y) ho hg he (hl r hr')
    ((F.smooth hr' y).of_le (by simp)) ((H.smooth hr' y).of_le (by simp))
    (fun c hc => hC (⟨r,hr'⟩,⟨c,hc⟩,y)) hp hm

end Flow

end ParabolicCurvature.Analysis
