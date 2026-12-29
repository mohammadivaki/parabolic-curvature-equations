import ParabolicCurvature.Labels
import ParabolicCurvature.EvolutionCalculus
import ParabolicCurvature.Gauss

/-! # Spatial graph coordinates transported by the normal motion -/
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open scoped RealInnerProductSpace
namespace Analysis

abbrev PatchSpace (n : ℕ) := ℝ × Ambient n
def sliceTime (t : ℝ) (r : ℝ) : ℝ := if t = 0 then 0 else r

structure GraphPatch {n : ℕ} (G : Point n → ℝ) (u : ℝ → Ambient n → ℝ)
    (t : ℝ) (x : Directions n) where
  X : PatchSpace n → Ambient n
  N : PatchSpace n → Ambient n
  smoothX : ContDiffAt ℝ ∞ X (t,0)
  smoothN : ContDiffAt ℝ ∞ N (t,0)
  center : N (t,0) = x.val
  unit : ∀ᶠ y in 𝓝 (t,(0 : Ambient n)), ‖N y‖ = 1
  image : ∀ᶠ y in 𝓝 (t,(0 : Ambient n)),
    X y = LabelFlow.G u (sliceTime t y.1) (N y)
  graph : ∀ w : Ambient n, ⟪x.val,w⟫ = 0 → ∀ᶠ v in 𝓝 (0 : Ambient n),
    ⟪w,X (t,v)⟫ = ⟪w,X (t,0)⟫ + ⟪w,v⟫
  motion : 0 < t → ∀ᶠ y in 𝓝 (t,(0 : Ambient n)),
    ParabolicCurvature.Evolution.D (1,0) X y = G (data (u y.1) (N y)) • N y

end Analysis
end ParabolicCurvature
