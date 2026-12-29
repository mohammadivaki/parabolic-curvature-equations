# Formalization of `doi:10.1016/j.na.2020.112174`

> **Version formalized** · The [published journal article](https://doi.org/10.1016/j.na.2020.112174) (2021), pp. 1–24. Equation numbers and page references follow this edition.

Lean 4 (`v4.37.0`) formalization of *Parabolic approaches to curvature equations* by Paul Bryan, Mohammad N. Ivaki and Julian Scheuer.

[Architecture](#architecture) · [Source Correspondence](#source-correspondence) · [Formalization Notes](#formalization-notes) · [Build and Verification](#build-and-verification)

## Source & Attribution

- **Title** · *Parabolic approaches to curvature equations*
- **Authors** · Paul Bryan, Mohammad N. Ivaki and Julian Scheuer
- **Source** · *Nonlinear Analysis* **203** (2021), 112174 · [DOI 10.1016/j.na.2020.112174](https://doi.org/10.1016/j.na.2020.112174)
- **Copyright of the journal article** · © 2020 Elsevier Ltd. All rights reserved.
- **Adaptation** · The Lean proofs and this guide were prepared with AI assistance. The formalization uses the spherical geometry and parabolic estimates in [Christoffel–Minkowski flows](https://github.com/mohammadivaki/christoffel-minkowski-flows/tree/e518bbe000a462e6dac9d06202b9f852d061632e).
- **Formalization license** · The project has no repository-wide license. The [PaperLib and TauCeti sources](https://github.com/mohammadivaki/christoffel-minkowski-flows/blob/e518bbe000a462e6dac9d06202b9f852d061632e/Vendor/README.md) retain their own copyright and license notices.

## Architecture

- [**Theorem 3.2**](ParabolicCurvature/EuclideanTheorems.lean#L29) gives global existence, uniqueness and convergence of the flow (3.2) in Euclidean space, [the sphere](ParabolicCurvature/CurvedTheorems.lean#L38), [hyperbolic space](ParabolicCurvature/CurvedTheorems.lean#L60) and [de Sitter space](ParabolicCurvature/CurvedTheorems.lean#L81). The limit is a strictly convex solution of (3.3).
- [**Corollaries 3.4 and 3.5**](ParabolicCurvature/Corollaries.lean#L47) treat prescribed curvature measures and equations (3.4) and (3.5). [**Corollary 3.6**](ParabolicCurvature/CurvedTheorems.lean#L102) applies the spherical case of Theorem 3.2 to the generalized $L_p$-Minkowski problem.
- [**Theorem 3.7**](ParabolicCurvature/EuclideanTheorems.lean#L33) and [**Theorem 3.13**](ParabolicCurvature/EuclideanTheorems.lean#L38) treat the Euclidean equation $F=s^{1-q}\phi(\nu)$ for $q>2$. Theorem 3.13 allows $F_*$ to be nonzero on the boundary of the positive cone.
- [**Theorem 3.16**](ParabolicCurvature/DeSitterTheorem.lean#L45) gives a strictly convex spacelike solution of $F=cs^{1-q}\phi(\nu)$ in de Sitter space for $q<0$ and some $c>0$.

[ParabolicCurvature.lean](ParabolicCurvature.lean) imports the project. The [project metadata](formalization.yaml) lists the main declarations. The [proof guide](PROOFS.md) follows the arguments in Sections 3–5.

## Source Correspondence

The declarations below belong to the namespace `ParabolicCurvature`.

<details>
<summary>§§2–3 · Geometry, curvature functions and prescribed curvature equations, pp. 4–12</summary>

- [Definition 2.1 and Assumption 2.2](ParabolicCurvature/CurvedQuadrics.lean) · The unit normals and support functions in the three curved ambient spaces.
- [Definition 2.3](ParabolicCurvature/CurvedBarriers.lean#L160) and [Definition 2.4](ParabolicCurvature/StructureDefs.lean#L16) · The two barriers in (2.2) and the inverse curvature function.
- [Assumption 3.1(i)–(ii)](ParabolicCurvature/StructureDefs.lean#L21) and [Assumption 3.1(iii)–(iv)](ParabolicCurvature/CurvatureDeSitter.lean#L17) · The hypotheses on $F$ in each ambient space.
- Theorem 3.2 · [`theorem_3_2_euclidean`](ParabolicCurvature/EuclideanTheorems.lean#L29), [`theorem_3_2_sphere`](ParabolicCurvature/CurvedTheorems.lean#L38), [`theorem_3_2_hyperbolic`](ParabolicCurvature/CurvedTheorems.lean#L60) and [`theorem_3_2_deSitter`](ParabolicCurvature/CurvedTheorems.lean#L81).
- [Corollary 3.4](ParabolicCurvature/Corollaries.lean#L47) and Corollary 3.5 · The prescribed curvature measure problem, [equation (3.4)](ParabolicCurvature/Corollaries.lean#L89) and [equation (3.5)](ParabolicCurvature/Corollaries.lean#L97).
- [Corollary 3.6](ParabolicCurvature/CurvedTheorems.lean#L102) · The [choice of the two barriers](ParabolicCurvature/Spherical.lean#L23) for $q>2$.
- [Theorem 3.7](ParabolicCurvature/EuclideanTheorems.lean#L33) and [Theorem 3.13](ParabolicCurvature/EuclideanTheorems.lean#L38) · The direct flow under Assumption 3.1 and the two alternatives under [Assumption 3.9](ParabolicCurvature/DirectStructure.lean#L16).
- [Remark 3.10](ParabolicCurvature/Latitude.lean#L37) · The rotational equation, [Firey’s integral identity](ParabolicCurvature/LatitudeFirey.lean) and strict positivity for $p\geq 1$.
- [Lemma 3.14](ParabolicCurvature/Quotient.lean#L87) and [Remark 3.15](ParabolicCurvature/Direct.lean#L57) · The [estimate for the contraction](ParabolicCurvature/Quotient.lean#L78) gives $\gamma=\ell-k+1$ for curvature quotients, including $\ell=n$.
- [Theorem 3.16](ParabolicCurvature/DeSitterTheorem.lean#L45) · The [Hessian condition (3.10)](ParabolicCurvature/DeSitterTest.lean#L27) along hyperbolic geodesics and the [two barriers](ParabolicCurvature/DeSitterExistence.lean#L42).

</details>

<details>
<summary>§4 · Evolution equations, pp. 13–16</summary>

- [Lemma 4.1](ParabolicCurvature/EvolutionSpeed.lean#L39) · The evolution of the normal speed and the [maximum principle](ParabolicCurvature/EvolutionSign.lean).
- [Lemma 4.2](ParabolicCurvature/EvolutionShape.lean#L49) · The [commutation formula](ParabolicCurvature/EvolutionCommutation.lean) and the evolution of the Weingarten operator.
- [Lemma 4.3](ParabolicCurvature/Evolution.lean#L39) and [Lemma 4.4](ParabolicCurvature/EvolutionSpeed.lean#L86) · The evolution of the inverse second fundamental form and of $\vartheta'(r)$.

</details>

<details>
<summary>§5 · Curvature estimates, long-time existence and convergence, pp. 16–22</summary>

- [Lemma 5.1(i)](ParabolicCurvature/Gradient.lean#L19) and [Lemma 5.1(ii)](ParabolicCurvature/NormalBounds.lean#L53) · The gradient estimate and bounds on the derivatives of the prescribed function.
- [Lemma 5.2](ParabolicCurvature/EvolutionGlobal.lean#L49) · The lower curvature bound in [nonpositive curvature](ParabolicCurvature/EvolutionFlat.lean#L48), [the sphere](ParabolicCurvature/EvolutionGlobal.lean#L75) and [de Sitter space](ParabolicCurvature/EvolutionGlobal.lean#L90).
- **§5.1, p. 19.** In Euclidean space, the [Gauss parametrization](ParabolicCurvature/SupportEquation.lean) gives (5.5). In the curved ambient spaces, the [dual flow](ParabolicCurvature/PolarDuality.lean#L59) gives the [higher derivative estimates for the radial graph](ParabolicCurvature/PolarRecovery.lean#L107).
- **§5.1, convergence.** Integration of the radial speed gives the [stationary equation](ParabolicCurvature/RayStationary.lean). In the curved cases, [distinct initial labels remain distinct at the limit](ParabolicCurvature/CurvedLabelEmbedding.lean#L91).
- **§5.2.** [Lemma 5.3](ParabolicCurvature/PowerHessian.lean#L55) estimates the mixed term in the Hessian of $s^{1-q}\phi$. [Equation (5.6)](ParabolicCurvature/EvolutionTop.lean#L41) gives the [upper curvature estimates](ParabolicCurvature/EvolutionGlobalPower.lean).
- **§5.3.** The [curvature estimates](ParabolicCurvature/DeSitterEstimate.lean#L56) and [concavity of the direct equation](ParabolicCurvature/PolarConcavity.lean#L71) give the higher estimates in de Sitter space.

</details>

## Formalization Notes

1. **Theorem 3.2.** A curvature function is symmetric in the principal curvatures. Strict monotonicity means $F_i>0$ on $\Gamma_+$. Smooth data on a closed annulus have smooth representatives on a neighborhood. Uniqueness concerns smooth admissible normal motions with the same initial embedding, in [Gauss coordinates](ParabolicCurvature/EuclideanMotion.lean#L32) in Euclidean space and [radial coordinates](ParabolicCurvature/CurvedConclusion.lean#L28) in the curved ambient spaces. In Euclidean space the support functions converge smoothly in Gauss coordinates. In the curved cases the graphs and normals converge smoothly in fixed angular coordinates. In the initial parametrization the embeddings converge uniformly. In the curved cases the normals also converge uniformly and the limiting map is an embedding.
2. **Corollary 3.4, p. 7.** The proof uses [strict convexity](ParabolicCurvature/Corollaries.lean#L43) in the differential sense. The spatial Hessian is positive definite off the origin, as required in (3.1).
3. **Remark 3.10, p. 11.** Put $h=\psi s^{p-1}$. Since $h_\theta+nG\tan\theta-G_\theta=kh\tan\theta$, the coefficient of the subtracted square is $(k+1)/(kh)$. The printed denominator is missing the factor $k$. The next display uses the correct factor. The [completion of the square](ParabolicCurvature/LatitudeIntegral.lean#L75) and the [strong minimum principle](ParabolicCurvature/LatitudeMinimum.lean#L32) give the conclusion.
4. **Theorem 3.16, p. 21.** In (5.7) write $F\geq f\geq c_0>0$. The constant $c_0$ need not equal the multiplier $c$ in $f=cs^{1-q}\phi(\nu)$. The [lower bound](ParabolicCurvature/DeSitterPowerData.lean#L95) follows from positivity on the compact set of arguments given by Lemma 5.1.

## Build and Verification

With [elan](https://github.com/leanprover/elan) installed, run the following commands at the repository root.

1. `lake exe cache get`
2. `lake build ParabolicCurvature`
3. `lake env lean Verify.lean`
4. `lake env lean --run Replay.lean`

The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean and its dependencies. [Verify.lean](Verify.lean) checks all 5,750 declaration entries, including 4,144 theorems in 362 modules. It checks the hypotheses of the eleven main statements and traces 355 dependencies across 34 proofs. No proof contains `sorry` or `admit`. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

[Replay.lean](Replay.lean) rechecks 5,700 distinct declarations in the Lean kernel over the external imports. The remaining entries consist of 47 identical repetitions and three compiler-generated runtime implementations. See the [verification transcript](VERIFICATION.txt).

<details>
<summary>Inspect the main results in Lean</summary>

`import ParabolicCurvature`<br>
`open ParabolicCurvature`<br>
`#check theorem_3_2_euclidean`<br>
`#check theorem_3_2_sphere`<br>
`#check theorem_3_2_hyperbolic`<br>
`#check theorem_3_2_deSitter`<br>
`#check corollary_3_4`<br>
`#check corollary_3_5_dual`<br>
`#check corollary_3_5_lp`<br>
`#check corollary_3_6`<br>
`#check theorem_3_7`<br>
`#check theorem_3_13`<br>
`#check theorem_3_16`<br>
`#print axioms theorem_3_2_sphere`<br>
`#print axioms theorem_3_16`

</details>
