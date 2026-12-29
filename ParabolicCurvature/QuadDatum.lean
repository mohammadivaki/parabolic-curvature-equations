import ParabolicCurvature.DeSitterCoordinates
import ParabolicCurvature.QuadModels

/-! # The prescribed functions in homogeneous ambient coordinates -/
noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis.Polar

open LabelFlow Continuation Space
open ParabolicCurvature.Evolution

variable {n : ℕ} {a b T t : ℝ} {F : (Fin n → ℝ) → ℝ}
    {u : ℝ → Ambient n → ℝ} {s : Ambient n → ℝ}
    {m : CurvedLaw} {R : RadialEquation F m} {Z : Geometry n m a b}
    {x : Directions n}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

open Real RoundSphere RadialEquation

theorem inverse_law {f : SphericalDatum n} {r : ℝ} {X N : Ambient (n+1)}
    (p q : Ambient (n+1) → Ambient (n+1))
    (hX : ContDiffAt ℝ ∞ p X) (hN : ContDiffAt ℝ ∞ q N)
    (hx : p X = X) (hn : q N = N)
    (hp : ∀ c : ℝ, 0 < c → p (c • X) = X)
    (hq : ∀ c : ℝ, 0 < c → q (c • N) = N)
    (hf : ContDiffAt ℝ ∞ f (r,X,N)) (h : 0 < f (r,X,N)) :
    LawAt (fun z => -(f (z.1,p z.2.1,q z.2.2))⁻¹) (r,X,N) := by
  constructor
  · have hh : ContDiffAt ℝ ∞ f (r,p X,q N) := by rw [hx,hn]; exact hf
    have hg : ContDiffAt ℝ ∞ (fun z : Args (Ambient (n+1)) => f (z.1,p z.2.1,q z.2.2))
        (r,X,N) :=
      hh.comp (f:=fun z : Args (Ambient (n+1)) => (z.1,p z.2.1,q z.2.2)) _
        (contDiffAt_fst.prodMk ((hX.comp _ (contDiffAt_fst.comp _ contDiffAt_snd)).prodMk
          (hN.comp _ (contDiffAt_snd.comp _ contDiffAt_snd))))
    exact (hg.inv (by simpa only [hx,hn] using h.ne')).neg
  · filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 from one_pos)] with c hc
    simp only [hp c hc,hx]
  · filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 from one_pos)] with c hc
    simp only [hq c hc,hn]

theorem spherical_law {f : SphericalDatum n} (hp : SphericalData F f a b)
    {r : ℝ} (hr : 0 < r) {X N : Ambient (n+1)} (hx : X ∈ RoundSphere.annulus n a b)
    (hn : ‖N‖ = 1) :
    LawAt (SphericalMotion.prescribed f) (r,X,N) ∧
      SphericalMotion.prescribed f (r,X,N) = -(f (r,X,N))⁻¹ := by
  let v : Directions (n+1) := ⟨N,by simpa using hn⟩
  let z : Directions (n+1) := ⟨X,by simpa using hx.1⟩
  refine ⟨?_,SphericalMotion.prescribed_eq (f:=f) _ z v⟩
  refine inverse_law angle angle (angle_smooth (norm_ne_zero_iff.mp (hx.1.trans_ne one_ne_zero)))
    (angle_smooth (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))) ?_ ?_ ?_ ?_
    (hp.smooth _ hr _ hx v) (hp.positive _ hr _ hx v)
  · simp [angle,hx.1]
  · simp [angle,hn]
  · intro c hc
    change angle (c • z.val) = z.val
    rw [angle_smul z hc]
  intro c hc
  change angle (c • v.val) = v.val
  rw [angle_smul v hc]

open HyperbolicMotion (project project_eq project_smul project_smooth)

theorem hyperbolic_law {f : HyperbolicDatum n} (hp : HyperbolicData F f a b)
    {r : ℝ} (hr : 0 < r) {X N : Ambient (n+1)} (hx : X ∈ HyperbolicMotion.annulus n a b)
    (hn : quad (-1) N N = 1) :
    LawAt (HyperbolicMotion.prescribed f) (r,X,N) ∧
      HyperbolicMotion.prescribed f (r,X,N) = -(f (r,X,N))⁻¹ := by
  have he : -1 * quad (-1) X X = 1 := by rw [hx.1]; norm_num
  have hu : 1 * quad (-1) N N = 1 := by rw [one_mul,hn]
  exact ⟨inverse_law _ _ (project_smooth he) (project_smooth hu) (project_eq he)
    (project_eq hu) (fun _ => project_smul he) (fun _ => project_smul hu)
    (hp.smooth _ hr _ hx _ hn) (hp.positive _ hr _ hx _ hn),HyperbolicMotion.prescribed_eq _ hx.1 hn⟩

theorem deSitter_law {f : DeSitterDatum n} (hp : DeSitterData F f a b)
    {r : ℝ} (hr : 0 < r) {X N : Ambient (n+1)} (hx : X ∈ DeSitterMotion.annulus n a b)
    (hn : N ∈ futureUnit n) :
    LawAt (DeSitterMotion.prescribed f) (r,X,N) ∧
      DeSitterMotion.prescribed f (r,X,N) = -(f (r,X,N))⁻¹ := by
  have he : 1 * quad (-1) X X = 1 := by rw [one_mul,hx.1]
  have hu : -1 * quad (-1) N N = 1 := by rw [hn.1]; norm_num
  exact ⟨inverse_law _ _ (project_smooth he) (project_smooth hu) (project_eq he)
    (project_eq hu) (fun _ => project_smul he) (fun _ => project_smul hu)
    (hp.smooth _ hr _ hx _ hn.1 hn.2) (hp.positive _ hr _ hx _ hn.1 hn.2),
    DeSitterMotion.prescribed_eq _ hx.1 hn.1⟩

theorem power_law {ψ : Ambient (n+1) → ℝ} {q : ℝ} (c : ℝ) (hp : HyperbolicTest ψ q)
    {r : ℝ} (hr : 0 < r) (X : Ambient (n+1)) {N : Ambient (n+1)} (hn : N ∈ futureUnit n) :
    LawAt (Slab.DeSitterPower.datum c q ψ) (r,X,N) ∧
      Slab.DeSitterPower.datum c q ψ (r,X,N) = c * r ^ (1-q) * ψ N := by
  have hu : -1 * quad (-1) N N = 1 := by rw [hn.1]; norm_num
  have hψ : ContDiffAt ℝ ∞ ψ (project (-1) N) := by rw [project_eq hu]; exact hp.smooth _ hn
  refine ⟨⟨?_,Eventually.of_forall fun _ => rfl,?_⟩,?_⟩
  · have hh : ContDiffAt ℝ ∞ (fun z => ψ (project (-1) z)) N :=
      hψ.comp N (f:=project (-1)) (project_smooth hu)
    have hh' : ContDiffAt ℝ ∞ (fun z : Args (Ambient (n+1)) => ψ (project (-1) z.2.2))
        (r,X,N) := hh.comp (g:=fun z : Ambient (n+1) => ψ (project (-1) z)) (f:=fun z : Args (Ambient (n+1)) => z.2.2) (r,X,N)
          (contDiffAt_snd.comp _ contDiffAt_snd)
    exact (contDiffAt_fst.rpow_const_of_ne hr.ne').mul (contDiffAt_const.mul hh')
  · filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 from one_pos)] with d hd
    simp only [Slab.DeSitterPower.datum,Slab.DeSitterPower.angular,project_smul hu hd,project_eq hu]
  simp only [Slab.DeSitterPower.datum,Slab.DeSitterPower.angular,project_eq hu]
  ring


end ParabolicCurvature.Analysis.Polar
