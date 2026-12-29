import ParabolicCurvature.GraphPatch
import ParabolicCurvature.EvolutionChange
import ParabolicCurvature.EvolutionTrace

/-! # The mixed shape operator and its inverse in a transported graph chart -/
noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature

namespace Analysis.GraphPatch
open ParabolicCurvature.Evolution

variable {n : ℕ} {u : ℝ → Ambient n → ℝ} {t : ℝ} {x : Directions n}
    {G : Point n → ℝ} (P : GraphPatch G u t x)
    (B : WeakLimit.Support (Ambient n) n)

def Xcol (y : PatchSpace n) (i : Fin n) :=
  D (0,Newton.direction B x i) P.X y

def Ncol (y : PatchSpace n) (i : Fin n) :=
  D (0,Newton.direction B x i) P.N y

def gram (y : PatchSpace n) : SqMat n :=
  Matrix.of (fun i j => ⟪P.Xcol B y i,P.Xcol B y j⟫)

def second (y : PatchSpace n) : SqMat n :=
  Matrix.of (fun i j => ⟪P.Xcol B y i,P.Ncol B y j⟫)

def shape (y : PatchSpace n) : SqMat n := (P.gram B y)⁻¹ * P.second B y

def chart : Chart n (PatchSpace n) (Ambient n) where
  z := (t,0)
  t := (1,0)
  e i := (0,Newton.direction B x i)
  X := P.X
  N := P.N
  B := innerSL ℝ
  K := 0
  σ := 1
  κ i := (B.radii x i)⁻¹
  A i j y := P.shape B y i j

def inv : MatrixField (PatchSpace n) n :=
  fun i j y => ((P.shape B y)⁻¹) i j

end Analysis.GraphPatch
end ParabolicCurvature
