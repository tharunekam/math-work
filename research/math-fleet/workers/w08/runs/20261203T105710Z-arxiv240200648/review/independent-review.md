# Independent source review of the Möbius alignment count

The nine proof components support the exact generic count in the registered problem `arxiv-2402.00648`. I found no mathematical gap in those components. I verified the theorem wiring and independently checked the exact 72,182 release bytes identified below. The narrow-import development harness passed. The official whole-file checker result is pending. The accompanying receipt identifies the versions reviewed.

## Fidelity to the paper and registered problem

Duff and Rydell give the formula for every integer $n\ge4$ and describe it as counting critical Möbius transformations for $2n$ generic real inputs and observations. The registered predicate differentiates the same sum of squared residuals, extended bilinearly to complex matrix coordinates. Its omission of the common derivative factor $2$ preserves the zero set. The nonzero determinant and nonvanishing denominators enforce an invertible transformation with every observed value in the affine chart. Its scaling condition selects a unique projective representative. The theorem asks for an equivalence with a finite type of size $3n-8$, so occurrences count distinct complex solutions. [Paper, §7.3, Conjecture 7.6(1) and following paragraph](https://arxiv.org/html/2402.00648v2#S7.SS3)

For the geometric interpretation, three distinct input-output pairs determine their Möbius transformation, and the evaluation map has a regular inverse on its orbit. This gives a smooth open orbit in the resectioning variety, intersected here with the affine chart of finite values. A proper boundary inside the smooth locus has dimension at most two. Its incidence with normal displacements has dimension at most $2+(n-3)=n-1$, since the orbit closure has dimension three. Thus generic observations avoid ED-critical points supported on its smooth boundary. The Lean statement uses the paper's alignment interpretation directly. This geometric observation explains how it matches the named ED degree. [Paper, §6, Proposition 6.7 and Theorem 6.6](https://arxiv.org/html/2402.00648v2#S6)

## Normalization and complete chart coverage

For lower-left coefficient $c\ne0$, scaling gives the unique representative $(a,b-at,1,-t)$, which evaluates to $a+b/(x-t)$. Its determinant is $-b$. The quotient-rule variations span $1,u,u^2$ with $u=(x-t)^{-1}$ whenever $b\ne0$. For $c=0$, invertibility forces the lower-right coefficient nonzero, giving $(b,a,0,1)$ and evaluation $a+bx$. Its variations span $1,x,x^2$, including the direction that moves the pole away from infinity. The code constructs the variations for arbitrary coefficients in each of these spans.

For every invertible matrix at least one coefficient in its first row is nonzero. Dividing by the first such coefficient realizes the registered normalization. The coordinate decoder is scale invariant, its composition with the encoder is the identity, and encoding a decoded matrix recovers it up to nonzero scale. Together with invariance of the critical differential, these are two-sided correspondences for the full four-direction predicate.

## Elimination and all exceptional roots

Write $P=\prod_i(t-X_i)$, $P_i=P/(t-X_i)$, $L=\sum_i(ny_i-\sum_j y_j)P_i$, $Q=n\sum_iP_i^2-(\sum_iP_i)^2$, and $H=2L'Q-LQ'$. Off the nodes, set $u_i=(X_i-t)^{-1}$ and $S_j=\sum_i u_i^j$, $Y_j=\sum_i y_i u_i^j$. The elimination uses

$$
A=nY_1-Y_0S_1,\quad C=nS_2-S_1^2,\quad
E=nY_2-Y_0S_2,\quad D=nS_3-S_1S_2.
$$

Since $P_i=-Pu_i$, $P'=-PS_1$, and $u_i'=u_i^2$, direct differentiation gives $L=-PA$, $Q=P^2 C$, and $H=2P^3(AD-EC)$. The finite moment equations imply $bC=A$ and $bD=E$ even when the complex Gram determinant vanishes. Thus every finite critical point yields a root before division. Conversely coprimeness of $H$ with $PLQ$ excludes nodes, zero amplitudes, and zero Gram determinants for every root. The inverse recovers $b=A/C$, $a=(Y_0-bS_1)/n$, and the remaining moment is precisely $AD=EC$. This rules out both spurious and missing finite solutions, including complex isotropic exceptions.

A critical affine map must satisfy $AD-EC=0$ with the moments formed using $u_i=X_i$. This obstruction is a real polynomial. Evaluating at $X=(1,-1,0,\ldots,0)$, $y=(1,1,0,\ldots,0)$ gives $-4n(n-2)\ne0$. This assignment only proves one polynomial nonzero. Distinct nodes and simultaneous nonvanishing on actual real data follow from the integral-domain product and density over the infinite field of reals. Each available affine critical point is excluded by the explicit factor.

An independent coefficient check also links the affine exclusion to the degree at infinity. Write $s=\sum_i X_i$, $d=n-2$, and use $A,C,E,D$ for the affine moments. From the first three coefficients of each omitted-node polynomial, the top two coefficients of $L$ are $A,E-sA$, and those of $Q$ are $C,2(D-sC)$. Hence the coefficient of $t^{3d-2}$ in $H$ is $2A(D-sC)-2(E-sA)C=2(AD-EC)$. This agrees with the separate affine-factor argument in the Lean source.

## Nonempty generic locus for all degrees

Put $d=n-2\ge2$. The centered numerator has degree at most $d$, and subtracting the common monomial $t^{n-1}$ from every $P_i$ shows $\deg Q\le2d$. The degree-$3d-1$ terms of $2L'Q-LQ'$ cancel, giving the upper bound $3d-2$.

The witness constructs a separable monic $P$ of degree $n$ with separable $Q=(n-1)(P')^2-nPP''$ of degree $2d$. For $B=t^n+t^{n-2}$, the leading coefficient of this Gram polynomial is $-2n$, and a linear or constant perturbation changes it only in degrees at most $n-1<2n-4$. A linear perturbation makes $P'$ coprime to $P''$ before the constant shift. At a zero of $P''$, the Gram there is $(n-1)(P')^2\ne0$. The resulting constant pencil in the Gram has no base point. Finitely many parameters must be avoided to give both $P$ and the Gram simple roots.

For that $Q$, choose $s$ such that $Q'(s)\ne0$ and $2dQ-(t-s)Q'$ has degree $2d-1$. The second exclusion removes one scalar since its top remaining coefficient depends linearly on $s$ with nonzero slope. Taking $M=(t-s)^d$ gives $2M'Q-MQ'=(t-s)^{d-1}(2dQ-(t-s)Q')$ of degree $3d-2$. It is coprime to $Q'$ because $Q$ is separable and $s$ avoids $Q'$. Varying $L=M-b$ gives a base-point-free pencil in $H$. Finitely many values of $b$ suffice to exclude repeated roots of $H$ and $L$, a common root of $H,P$, or a common root of $L,Q$. At roots of $L$ and $Q$, the defining expression for $H$ then proves the remaining coprimalities. The constant variation contributes degree at most $2d-1<3d-2$. The finite-exception argument follows from the nonzero Wronskian of a nonconstant fraction in characteristic zero.

The simple roots of $P$ give distinct complex nodes. Lagrange interpolation of a polynomial of degree at most $n-2$ yields weights summing to zero, realizing the chosen $L$ as a centered numerator. Certificates use the leading coefficients, resultants against derivatives, and resultants for coprimalities. The code proves specialization with padded degrees to account for degree drops. The constructed complex witness proves that the polynomial with real coefficients is nonzero. Multiplication by the independently nonzero affine obstruction maintains nonzeroness and enforces every required condition for real observations. The real complement also meets the injective-node locus since the Vandermonde polynomial is nonzero.

## Independent check at $n=4$

For $X=(0,1,2,3)$ and $y=(0,1,4,2)$, exact rational arithmetic gives

$$
L=18t^2-66t+42,\qquad Q=20t^4-120t^3+268t^2-264t+108,
$$
$$
H=96(5t^4-17t^3+9t^2+28t-33).
$$

The monic gcd over the rationals is one for each pair $(H,H'),(H,PLQ),(Q,Q'),(Q,L)$. The primitive quartic has discriminant $-16306447$. The affine obstruction evaluates to $240$. Four distinct admissible finite complex poles therefore occur for these data. In the uniform witness proof, $n=4$ gives $d=2$, and the two strict degree comparisons above both become $3<4$.

## Assembly of the registered theorem

The assembly takes the product of the nonzero real critical certificate and affine factor. Off its zero set the affine summand has an empty subtype. The explicit equivalence then composes the normalized matrix correspondence, deletion of this empty summand, the one-root/one-triple correspondence and the distinct-root count for a separable polynomial over the complex numbers. Degree transport gives the literal target size. The proof refers to the registered theorem only through its type in the declaration of OMA.solution. The available certificates already imply all the properties used in the count, so the final proof can ignore the redundant injectivity assumption.

## Final byte review

I independently hashed the assembled proof, obtaining SHA-256 9356914b8524be58d597ebdbe8bef18d6c97b4b5b2f22c199d8bd82d7f14db39 and Git blob bb3ea4049facd7c6659425a8c988b35fbefa1496. All ten labeled component bodies matched their reviewed sources byte for byte after removing the development imports and outer blank lines. The single import is the original statement module. The single reference to the registered main theorem supplies its type. The only option change locally raises the heartbeat budget. I found no placeholder, additional axiom, or unsafe mechanism in the assembled file. The author confirmed the hash was stable. I rehashed both the candidate and the copy in the submission checkout and checked the Git objects in local commit 19027beeed380258dbd848c3cc2117de1e73d6bb. The released proof and registered statement match their reviewed blobs.

## Prior work and review scope

The authors' November 2026 revision presents part (1) as conjectural. A targeted search for the formula, resectioning and Möbius alignment found no later primary paper proving this exact alignment count. Finkel and Rodriguez's related result concerns one-dimensional line multiview varieties, which the source itself records separately in §7.2. This is a bounded literature search, and cannot establish research priority. [Duff–Rydell](https://arxiv.org/html/2402.00648v2#S7.SS3) · [Finkel–Rodriguez](https://arxiv.org/abs/2512.18521)

The independent review used source inspection and exact rational calculations. The development receipt records Lean 4.33.1, exit code zero, and only propext, Classical.choice and Quot.sound for OMA.solution. Its warning is attached to the original imported statement placeholder. The stock linter accepted the exact target and import. The official whole-file checker result and publication status remain unverified in this receipt.
