# Chebyshev cubic constructions

For an integer $B\ge3$, use $a=1$ when $B$ is odd, $a=4$ when $B\equiv0\pmod4$, and $a=8$ when $B\equiv2\pmod4$. Define

$$
\begin{aligned}
h&=(B^2-4)/a, & u&=B(B-2)/a, & v&=B(B+2)/a,\\
A&=Bh, & t&=Ab+B,\\
c&=A^2b^3+3BAb^2+3(B^2-1)b+a,\\
m&=(c-a-b)/(ab).
\end{aligned}
$$

These choices make $u,h,v,m$ integers for every positive integer $b$. The regular-input formulas for the three choices of $a$ are included in the Lean source.

The two unconditional factor identities are $cu+1=(bu+1)(t-1)^2$ and $cv+1=(bv+1)(t+1)^2$. Also $au+1=(B-1)^2$ and $av+1=(B+1)^2$. Thus $u$ and $v$ are square-producing inputs.

Writing $D=B^2-3$, the identity $ch+1=(bh+1)(t^2-3)$ supplies input $h$ whenever $t^2-Dz^2=3$. Its square root is $D(bh+1)z$. The regular input $m$ has square root $(am+1)(bm+1)$.

The seed $(t,z)=(B,\pm1)$ has norm three. Multiplication by an integer norm-one Pell unit preserves this norm. Selecting powers with $t\equiv B\pmod A$ gives integral $b$. After dividing the coefficients by $g=\gcd(a,b,c)$, multiply each known input by $g$.

For $B=3$, the first positive specialization is $(1,176,1230835585)$, with inputs $3,5,15,6993383$.

## Exact finite searches

The candidate generator for $3\le B\le64$, unit powers at most 32, and primitive third coefficients of at most 120 decimal digits produced 95 distinct curves. The published first thirty subgroup searches use signed combinations of the four points at $0,u,h,v$, with total absolute coefficient value at most six, together with all rational two-torsion translates. Each returns the four constructed positive inputs.

The primitive modular search for $3\le B\le16$ and unit powers at most 2000 covers 14,423 integral specializations. It checks every positive primitive input through 8192. Every case has exactly its three fixed inputs in this interval. The 127,224 known-mark residue controls passed, and zero additional candidates survived.

Run the default command in the verifier to repeat that finite search. Coefficient normalization is part of the computation. [primitive-chebyshev-input-sieve.mjs](primitive-chebyshev-input-sieve.mjs)

The general polynomial and square identities are formalized in Lean. Their pinned stock-Lean verification is tracked by workflow run 47589920831. [ChebyshevFamilies.lean](../ChebyshevFamilies.lean)
