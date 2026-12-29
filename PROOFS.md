# Proof guide

The entry point is [ParabolicCurvature.lean](ParabolicCurvature.lean). The links below follow the argument in Sections 3–5. The names in [Verify.lean](Verify.lean) specify which intermediate results the dependency audit looks for in the proof terms.

## Euclidean case of Theorem 3.2

1. [PrescribedAnnulus](ParabolicCurvature/PrescribedAnnulus.lean) records the positive function $f$, the two barriers and the Hessian condition. The proof passes to $P=1/f$ and hence $\varphi=-P$. [DatumExtension](ParabolicCurvature/DatumExtension.lean) supplies a positive smooth extension on the range of the flow.
2. In Gauss coordinates the eigenvalues of $\nabla^2s+s g$ are the principal radii. [SupportEquation](ParabolicCurvature/SupportEquation.lean) and [SpectralSpeed](ParabolicCurvature/SpectralSpeed.lean) express (5.5) on the open set of positive radii. [CurvatureParabolic](ParabolicCurvature/CurvatureParabolic.lean) and [CurvatureConcavity](ParabolicCurvature/CurvatureConcavity.lean) give ellipticity and concavity in the Hessian variables.
3. [GraphSlab](ParabolicCurvature/GraphSlab.lean) passes from the smooth support equation to the coordinates used in the evolution formulas of Section 4. [EvolutionGlobal](ParabolicCurvature/EvolutionGlobal.lean) gives the inverse curvature estimate in Lemma 5.2. The speed inequality and the boundary condition on $F_*$ give an upper curvature bound.
4. [ParabolicRegularity](ParabolicCurvature/ParabolicRegularity.lean) and [ParabolicContinuation](ParabolicCurvature/ParabolicContinuation.lean) give higher estimates and continuation. [LabelsUnique](ParabolicCurvature/LabelsUnique.lean) treats the normal parametrization.
5. [RayFlow](ParabolicCurvature/RayFlow.lean) integrates the speed along each fixed radial direction as on page 19. [RayStationary](ParabolicCurvature/RayStationary.lean) shows that the limiting surface satisfies (3.3). The proof of [theorem_3_2_euclidean](ParabolicCurvature/EuclideanTheorems.lean) includes uniqueness among the motions in [EuclideanMotion](ParabolicCurvature/EuclideanMotion.lean). The limit has a smooth strictly convex Gauss parametrization. The convergence asserted for the original labels is uniform. The proof does not establish smooth convergence in those labels.

### Smooth spectral functions

The smooth dependence of $F$ on the shape operator at a repeated eigenvalue needs a separate argument in Lean. [SpectralInversion](ParabolicCurvature/SpectralInversion.lean) and [SpectralApprox](ParabolicCurvature/SpectralApprox.lean) give polynomial approximations to truncated Fourier integrals. The proof averages over permutations and passes to elementary symmetric polynomials. [SpectralNear](ParabolicCurvature/SpectralNear.lean) controls roots of nearby polynomials, and [SpectralExtension](ParabolicCurvature/SpectralExtension.lean) proves convergence of the smooth extension. [SpectralGlobal](ParabolicCurvature/SpectralGlobal.lean) joins the local factorizations by a partition of unity. Thus [symmetric_factorization](ParabolicCurvature/EuclideanTheorems.lean) is a theorem for every dimension.

## Applications

- [Corollaries 3.4 and 3.5](ParabolicCurvature/Corollaries.lean) use the positive normalized root of $\sigma_k$. The homogeneity of the data gives both barriers. The proof verifies the Hessian condition with the support held fixed. Ordinary strict convexity alone need not give a positive definite Hessian. For $n=3$ and $k=1$, the choice $\phi(u)=1/\sum_i u_i^4$ gives $\sum_i x_i^4$, whose Hessian vanishes in direction $e_2$ at $e_1$.
- [Theorems 3.7 and 3.13](ParabolicCurvature/EuclideanTheorems.lean) use the direct flow of Section 5.2. [PowerHessian](ParabolicCurvature/PowerHessian.lean) treats the mixed term in Lemma 5.3. [EvolutionGlobalPower](ParabolicCurvature/EvolutionGlobalPower.lean) separates the two upper curvature estimates in Theorem 3.13.
- In [Lemma 3.14](ParabolicCurvature/Quotient.lean) the contraction over $i$ is explicit. The proof estimates each nonnegative summand and obtains $\gamma=\ell-k+1$. [DirectRatio](ParabolicCurvature/DirectRatio.lean) transfers the lemma to the normalized quotient before applying Theorem 3.13.
- In [Remark 3.10](ParabolicCurvature/Latitude.lean) the input is the scalar rotational equation with its two principal radii. [LatitudeFirey](ParabolicCurvature/LatitudeFirey.lean) proves the integral identity. [LatitudePower](ParabolicCurvature/LatitudePower.lean) completes the square and obtains a linear differential inequality for $G$ on compact latitude intervals. A zero of $G$ would force $h\cos^k\theta$ to be constant from that latitude to the north pole. Its value at the pole is zero, contradicting positivity in the interior.

## Curved ambient spaces

[CurvedForms](ParabolicCurvature/CurvedForms.lean) treats the spherical, hyperbolic and de Sitter metrics. [CurvedQuadrics](ParabolicCurvature/CurvedQuadrics.lean) identifies the unit normals and support functions. [CurvedBarriers](ParabolicCurvature/CurvedBarriers.lean) proves the comparison conditions at the two round barriers from the coordinate formulas at zero slope. [CurvedCharts](ParabolicCurvature/CurvedCharts.lean) applies the curvature estimates to finite flows. [CurvedEvolve](ParabolicCurvature/CurvedEvolve.lean) gives the normal motion, uniqueness within the radial formulation and smooth convergence of the graphs and normals in fixed angular coordinates.

The following hypotheses remain in the geometric existence theorems.

| Conclusion | Geometric input still required |
| --- | --- |
| Theorem 3.2 on the sphere and Corollary 3.6 | [SphereConstruction](ParabolicCurvature/SphereFlow.lean) requires an elliptic radial equation, the identification of its curvatures, tilt and datum, the dual equation and local frames. The proof of Corollary 3.6 constructs the two barriers and applies the spherical theorem. |
| Theorem 3.2 in hyperbolic and de Sitter space | [HyperbolicConstruction and DeSitterConstruction](ParabolicCurvature/LorentzFlow.lean) require the corresponding radial and dual equations and frames. [Duality](ParabolicCurvature/CurvedDual.lean) includes the passage from a finite radial flow to a concave dual flow and recovery of derivatives of the original graph. |
| Theorem 3.16 | [DeSitterPowerModel](ParabolicCurvature/DeSitterExistence.lean) requires the radial equation, the shape matrix as a function of the Hessian, a compact parametrization of the derivatives through order two by the frame and principal curvatures, and the geometric identities in [PowerCoordinates](ParabolicCurvature/DeSitterCoordinates.lean). The proof uses concavity of the direct equation. |

For Theorem 3.16, [DeSitterTest](ParabolicCurvature/DeSitterTest.lean) applies (3.10) along hyperbolic geodesics. If $q<0$, comparison gives $\phi^{1/q}\leq B\cosh r$, and hence $\cosh^{1-q}r\,\phi\geq B^q\cosh r$. This justifies the outer barrier uniformly without assuming a positive lower bound for $\phi$ on the whole hyperboloid. [DeSitterEstimate](ParabolicCurvature/DeSitterEstimate.lean) gives the curvature bounds in Section 5.3.
