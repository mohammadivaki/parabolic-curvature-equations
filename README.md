# Parabolic approaches to curvature equations

Lean 4 formalization of [*Parabolic approaches to curvature equations*](https://doi.org/10.1016/j.na.2020.112174) by Paul Bryan, Mohammad N. Ivaki and Julian Scheuer, *Nonlinear Analysis* **203** (2021), 112174.

[Proof guide](PROOFS.md) · [Formalization Notes](#formalization-notes) · [Verification](VERIFICATION.txt)

## Source Correspondence

The numbering follows the published article. The declarations belong to the namespace `ParabolicCurvature`.

| Paper | Lean declaration | Scope |
| --- | --- | --- |
| Theorem 3.2 | [`theorem_3_2_euclidean`](ParabolicCurvature/EuclideanTheorems.lean) | Euclidean normal flow, uniqueness and convergence |
| Theorem 3.2 | [`theorem_3_2_sphere`, `theorem_3_2_hyperbolic`, `theorem_3_2_deSitter`](ParabolicCurvature/CurvedTheorems.lean) | Normal flows, dual curvature equations and convergence in the three curved ambient spaces |
| Corollaries 3.4 and 3.5 | [`corollary_3_4`, `corollary_3_5_dual`, `corollary_3_5_lp`](ParabolicCurvature/Corollaries.lean) | Prescribed curvature measures, (3.4) and (3.5) |
| Corollary 3.6 | [`corollary_3_6`](ParabolicCurvature/CurvedTheorems.lean) | Spherical prescribed power and the two barriers |
| Theorem 3.7 | [`theorem_3_7`](ParabolicCurvature/EuclideanTheorems.lean) | General Euclidean prescribed power |
| Remark 3.10 | [`Latitude.remark_3_10`](ParabolicCurvature/Latitude.lean) | Strict positivity from the rotational equation for $p\geq 1$ |
| Theorem 3.13 | [`theorem_3_13`](ParabolicCurvature/EuclideanTheorems.lean) | Both alternatives under Assumption 3.9 |
| Lemma 3.14 and Remark 3.15 | [`lemma_3_14`](ParabolicCurvature/Quotient.lean), [`Analysis.remark_3_15`](ParabolicCurvature/Direct.lean) | Curvature quotients, including $\ell=n$ |
| Theorem 3.16 | [`theorem_3_16`](ParabolicCurvature/DeSitterTheorem.lean) | Direct flow in de Sitter space for $q<0$ |
| Lemmas 4.1–4.4 | [Speed and radial function](ParabolicCurvature/EvolutionSpeed.lean), [second fundamental form](ParabolicCurvature/EvolutionShape.lean), [inverse form](ParabolicCurvature/Evolution.lean) | Evolution identities in a principal frame |
| Lemmas 5.1–5.3 | [Gradient](ParabolicCurvature/Gradient.lean), [normal bounds](ParabolicCurvature/NormalBounds.lean), [curvature estimates](ParabolicCurvature/EvolutionGlobal.lean), [power Hessian](ParabolicCurvature/PowerHessian.lean) | Estimates used in Section 5 |

## Formalization Notes

**Theorem 3.2.** As a curvature function, $F$ is symmetric in the principal curvatures. Strict monotonicity means $F_i>0$ on $\Gamma_+$. Smooth data on a closed annulus have smooth representatives on a neighborhood. In the Euclidean case, uniqueness is among smooth strictly convex motions with the prescribed initial parametrization and smooth Gauss coordinates. The supports converge smoothly and the embeddings converge uniformly in the initial labels. In the curved ambient spaces, [uniqueness](ParabolicCurvature/CurvedConclusion.lean) is among smooth admissible normal motions in radial coordinates with the same initial embedding. The graphs and normals converge smoothly in fixed angular coordinates. The embeddings and normals converge uniformly in the initial labels, and the limiting map is an embedding.

**Corollary 3.4.** The spatial Hessian is positive definite off the origin. This is the differential interpretation of strict convexity needed for (3.1).

**Remark 3.10, page 11.** Put $h=\psi s^{p-1}$. Since $h_\theta+nG\tan\theta-G_\theta=kh\tan\theta$, the coefficient of the subtracted square is $(k+1)/(kh)$. The printed denominator is missing the factor $k$. The next display uses the correct factor. The [calculation](ParabolicCurvature/LatitudeIntegral.lean) and the [strong minimum principle](ParabolicCurvature/LatitudeMinimum.lean) give the conclusion of the remark.

**Theorem 3.16, (5.7).** Write $F\geq f\geq c_0>0$. The constant $c_0$ need not equal the multiplier $c$ in $f=cs^{1-q}\phi(\nu)$. The [lower bound](ParabolicCurvature/DeSitterPowerData.lean) follows from positivity on the compact range furnished by Lemma 5.1.

## Build and Verification

Use the [Lean toolchain](lean-toolchain) and the [pinned dependencies](lake-manifest.json).

```sh
lake build
lake env lean Verify.lean
lake env lean --run Replay.lean
```

[Verify.lean](Verify.lean) checks project declarations, the inputs of the eleven main statements and the dependencies of selected proofs. [Replay.lean](Replay.lean) rechecks project declarations in Lean’s kernel over the imported libraries. The [verification record](VERIFICATION.txt) includes the axiom reports. A successful replay verifies each theorem with its hypotheses.

## Source and Attribution

The formalization was prepared with AI assistance. It uses the [Christoffel–Minkowski flows library](https://github.com/mohammadivaki/christoffel-minkowski-flows/tree/e518bbe000a462e6dac9d06202b9f852d061632e), Mathlib and the [PaperLib and TauCeti sources](https://github.com/mohammadivaki/christoffel-minkowski-flows/blob/e518bbe000a462e6dac9d06202b9f852d061632e/Vendor/README.md) included in that library.
