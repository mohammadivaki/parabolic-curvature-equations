import ParabolicCurvature.SpectralComplex
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! # The truncated Fourier integral on complex arguments -/

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace ParabolicCurvature.Invariants

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000


open MeasureTheory
open scoped FourierTransform SchwartzMap

variable {n : ℕ}

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

def wave (v : V n) (x : Fin n → ℂ) : ℂ :=
  Complex.exp (↑(2 * Real.pi) * (∑ j, (v j : ℂ) * x j) * Complex.I)

def trunc (f : V n → ℂ) (i : ℕ) (x : Fin n → ℂ) : ℂ :=
  ∫ v in closedBall (0 : V n) (i:ℝ), wave v x * f v

end ParabolicCurvature.Invariants
