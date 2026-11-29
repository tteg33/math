# Logarithmic growth and radial subspaces

Let $M\subseteq B(H)$ be a concrete von Neumann algebra on a nonzero complex Hilbert space. Suppose that the unit vector $\Omega$ represents a faithful tracial state on $M$. For every invertible $S\in M$, the selfadjoint operators

$$
L_n=\frac{1}{2n}\log\bigl((S^n)^*S^n\bigr),\qquad n\geq 1,
$$

converge strongly to a bounded selfadjoint $L\in M$. If $L$ is nonscalar, there is an $r>0$ for which the radial subspace $E(S,r)$ is closed, nonzero, proper and invariant under every bounded operator commuting with $S$. The hypothesis on $\Omega$ means that $\tau(A)=\langle\Omega,A\Omega\rangle$ is tracial and is faithful on positive operators. The dynamical conclusion depends on checking nonscalarity for the particular operator. [Strong-limit theorem](HaagerupSchultz/LogPowerConvergence.lean) · [Radial cutoff theorem](HaagerupSchultz/DiskDimensionThreshold.lean) · [Ambient commutant invariance](HaagerupSchultz/Radial.lean)

## A bound on logarithmic displacement

Write $\|A\|_2=\|A\Omega\|$. For an invertible $A\in M$ and a selfadjoint $Y\in M$, the proof establishes

$$
\big\|\log(A^*e^Y A)-\log(A^*A)\big\|_2\leq\|Y\|_2.
$$

This is the exponential metric inequality for the positive cone in the form used here. To see where the bound comes from, join the two arguments of the logarithm by $X(t)=A^*e^{tY}A$. For a strictly positive $X$, set $R_u=(1+u(X-1))^{-1}$. The continuous functional calculus and one-variable integration give

$$
\log X=\int_0^1 (X-1)R_u\,du,\qquad \int_0^1 R_u^2\,du=X^{-1}.
$$

Differentiating the first identity along the path gives $\frac{d}{dt}\log X(t)=\int_0^1 R_u X'(t)R_u\,du$, with the resolvents evaluated at $X(t)$. For $C=e^{tY/2}A$, one has $X=C^*C$ and $X'=C^*YC$. Put $K_u=CR_u$. The second integral identity then gives $\int K_u^*K_u\,du=\int K_uK_u^*\,du=1$. To bound the derivative, let $v=(\int K_u^*YK_u\,du)\Omega$ and integrate $2\operatorname{Re}\langle K_uv,YK_u\Omega\rangle\leq\|K_uv\|^2+\|YK_u\Omega\|^2$. The first normalization integrates the first square to $\|v\|^2$. Traciality and the second normalization integrate the other square to $\|Y\Omega\|^2$. Thus $\|v\|\leq\|Y\Omega\|$. The mean value inequality on $[0,1]$ gives the displayed displacement bound. A faithful trace is needed later for strong convergence on all of $H$. The displacement bound itself works for every represented tracial state. [Integral of resolvents](HaagerupSchultz/LogResolvent.lean) · [Derivative of the logarithm](HaagerupSchultz/LogResolventDerivative.lean) · [Tracial integral bound](HaagerupSchultz/DiskDimensionMetric.lean) · [Normalization](HaagerupSchultz/DiskDimensionGeodesic.lean) · [Displacement](HaagerupSchultz/DiskDimensionDisplacement.lean)

## Why the logarithms converge

Set $x_n=\log((S^n)^*S^n)\Omega$. Apply the displacement bound with $A=S^n$ and $Y=\log((S^m)^*S^m)$. Because $S^{n+m}=S^m S^n$, it gives $\|x_{n+m}-x_n\|\leq\|x_m\|$. Fekete's lemma gives a speed $a=\lim_n\|x_n\|/n=\inf_{n\geq1}\|x_n\|/n$.

If $a=0$, the normalized vectors converge to zero. If $a>0$, fix $0<b<a$. There are arbitrarily large indices $N$ for which $\|x_N\|-bN$ is the greatest value so far. For $1\leq k\leq N$,

$$
\|x_N-x_k\|\leq\|x_{N-k}\|\leq\|x_N\|-bk,\qquad \|x_k\|\geq bk.
$$

Expanding squared norms gives $\operatorname{Re}\langle x_N/\|x_N\|,x_k/k\rangle\geq b$. Hence $x_k/k$ lies within squared distance $\|x_k/k\|^2-b^2$ of $b x_N/\|x_N\|$. Two large indices share such an $N$. Letting $b$ approach $a$ proves that $x_n/n$ is Cauchy. This argument gives norm convergence on $\Omega$ without a compactness assumption on the unit sphere. [Hilbert-space drift theorem](HaagerupSchultz/HilbertDrift.lean)

The bound $\|L_n\|\leq\log\max(1,\|S\|,\|S^{-1}\|)$ follows from the spectral bounds on $(S^n)^*S^n$ and its inverse. Faithfulness makes $\Omega$ separating for $M$, so the commutant orbit $M'\Omega$ is dense. Convergence on $\Omega$ extends to that orbit by commutation, and uniform boundedness extends it to all of $H$. The strong limit belongs to the bicommutant and is selfadjoint. [Uniform bound](HaagerupSchultz/LogPowerLimit.lean) · [Strong operator limit](HaagerupSchultz/VacuumStrongLimit.lean)

## Why a nonscalar limit gives a proper subspace

A vector $x$ belongs to $E(S,r)$ if there are $x_n\to x$ such that $\|S^n x_n\|=O(s^n)$ for every $s>r$. The approximants can depend on $n$. The identity $\|S^n y\|=\|e^{nL_n}y\|$ is exact for $n\geq1$. [Definition of the radial space](HaagerupSchultz/Radial.lean) · [Power identity](HaagerupSchultz/NormalizedLogPower.lean)

Choose two points $\lambda_-<\lambda_+$ in the spectrum of $L$, and levels $\lambda_-<a<b<\lambda_+$. Take bounded continuous functions $f,g$ with values in $[0,1]$, with $f(\lambda_-)>0$ and $g(\lambda_+)>0$, supported respectively in $({-}\infty,a]$ and $[b,\infty)$. Continuous functional calculus preserves strong convergence on this uniformly bounded sequence of selfadjoint operators. For a vector $y$ with $f(L)y\ne0$, the vectors $f(L_n)y\to f(L)y$ satisfy $\|S^n f(L_n)y\|\leq e^{na}\|y\|$. They exhibit a nonzero element of $E(S,e^a)$.

For $x\in E(S,e^a)$ with approximants $x_n$, the other cutoff satisfies $\|g(L_n)x_n\|\leq e^{-nb}\|S^n x_n\|\to0$, since a growth rate strictly between $e^a$ and $e^b$ can be used. Boundedness and strong convergence give $g(L)x=0$. Since $g(L)\ne0$, its kernel is proper. Thus $0\ne E(S,e^a)\subseteq\ker g(L)\ne H$. Closedness follows by diagonal selection of approximants. Commuting operators preserve the space by applying them to those approximants. [Strong functional calculus](HaagerupSchultz/DiskDimensionCutoff.lean) · [Two cutoffs and nontriviality](HaagerupSchultz/DiskDimensionThreshold.lean)

## Which projection the cutoff selects

For each real $a$, the radial space $E(S,e^a)$ is the closed spectral subspace of $L$ below and including $a$. The formal statement uses continuous functional calculus. Let $F_b$ be the closed span of the ranges of $f(L)$ for continuous cutoffs $0\leq f\leq1$ vanishing above some $c<b$. Then $E(S,e^a)=\bigcap_{b>a}F_b$. Intersecting from above retains eigenvectors with eigenvalue exactly $a$. For the adjoint inverse, the normalized Gram logarithms are $-L_n$. Consequently $E(S,e^a)^\perp$ is the closed span of the radial spaces $E((S^*)^{-1},e^b)$ with $b<-a$. [Spectral characterization](HaagerupSchultz/RadialSpectralLimit.lean) · [Reciprocal cut](HaagerupSchultz/RadialInverseCut.lean)

Let $\nu$ be the scalar spectral measure of $L$ on $\Omega$. If $\nu(\{a\})=0$, continuous lower and upper ramps on either side of $a$ give $\tau(P_{E(S,e^a)})=\nu(({-}\infty,a])$. The same ramps prove stability. Suppose $S_j$ and $S$ have respective strong logarithmic limits $L_j$ and $L$ in the same algebra. If $L_j\to L$ strongly and $\sup_j\|L_j\|<\infty$, then $P_{E(S_j,e^a)}\to P_{E(S,e^a)}$ strongly at every such threshold. Here the uniform bound is on the logarithmic limits. The operator norms of the differences of the projections need not approach zero. [Ramps around the projection](HaagerupSchultz/RadialCutoffBounds.lean) · [Spectral trace](HaagerupSchultz/VacuumSpectralCut.lean) · [Strong convergence of projections](HaagerupSchultz/RadialCutConvergence.lean)

To verify convergence of the $L_j$ in a family of similar operators, write $v_j=L_j\Omega$ and $u_j=\tfrac12\log(S_j^*S_j)\Omega$. The same record-index argument gives $\|u_j-v_j\|^2\leq\|u_j\|^2-\|v_j\|^2$. Thus $u_j\to w$ and $\|v_j\|\to\|w\|$ imply $v_j\to w$. Similarity preserves $\|v_j\|$ because conjugating every power by the same invertible element changes the unnormalized tracial logarithmic displacement by a bounded amount. At an exterior center the Bishop package uses the angular vacuum law to compute this speed. [Supporting inequality](HaagerupSchultz/LogPowerSupport.lean) · [Similarity invariance](HaagerupSchultz/SimilarityDrift.lean)

## Relation to the Brown-measure dimension formula

The full Haagerup–Schultz theorem identifies the trace of the radial projection for a translated operator with the Brown mass of the corresponding closed disk. Its proof covers singular translates, arbitrarily chosen radii and general Borel spectral subspaces. The invertible-operator argument above has a smaller conclusion. It gives nontriviality when the logarithmic limit is nonscalar. A companion Lean theorem gives an upper bound on the projection trace from the limiting tracial masses of the regularized singular-value cutoffs $(1+s^{-2n}(S^n)^*S^n)^{-1}$ at larger radii $s$. The Brown-measure equality for general disks remains open in this package. [Resolvent characterization of radial vectors](HaagerupSchultz/DiskDimension.lean) · [One-sided trace estimate](HaagerupSchultz/DiskDimensionTrace.lean)

Haagerup and Schultz give the radial-space definition in §3, the disk dimension formula in Lemmas 7.16 and 7.18 and Corollary 7.19, and strong convergence of singular-value roots for general operators in Theorem 8.1. For related positive-cone geometry and von Neumann algebra multiplicative ergodic theory, see Andruchow–Larotonda and Bowen–Hayes–Lin. [Haagerup–Schultz, *Publications mathématiques de l'IHÉS* (2009)](https://doi.org/10.1007/s10240-009-0018-7) · [Andruchow–Larotonda (2006)](https://doi.org/10.1112/S0024610706022848) · [Bowen–Hayes–Lin (2021)](https://doi.org/10.1007/s00220-021-04043-9)
