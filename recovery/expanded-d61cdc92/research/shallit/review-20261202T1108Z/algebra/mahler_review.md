# Independent audit: rational independence of the four indicator series

## Verdict and scope

The rational-independence proposition in the existing research note is correct.
This is an independent mathematical review, with exact finite algebra replay,
of the note `/tmp/shallit-8d35-compute/mahler_pencil.md`, SHA256
`81b8c2f0c9ce8d3175931ae61801368b2b933b4db294e9e9abd370d50701b6d4`.

It does **not** prove the scalar Hankel conjecture. In particular, rational
independence of four infinite series does not by itself give the sharp finite
vanishing-order estimate needed for every scalar Hankel matrix.

## Complete argument for the proposition

Let `a` be the fixed point beginning with 1 of the four substitutions
`1 -> 12`, `2 -> 23`, `3 -> 14`, `4 -> 32`. Work in the field of formal Laurent
series over Q. For each letter j define

    A_j(z) = sum_{n >= 0} [a(n) = j] z^n.

The morphism gives `A(z) = M(z) A(z^2)`, where

    M(z) = [[1, 0, 1, 0],
            [z, 1, 0, z],
            [0, z, 0, 1],
            [0, 0, z, 0]].

The determinant is `z(z-1)(z+1)`, a nonzero polynomial, so multiplication by
M is injective on polynomial row vectors.

Suppose there is a nonzero polynomial row R with `R(z) A(z) = 0`. Among all
such rows choose one of minimum maximum coordinate degree D. Such a minimum
exists in the natural numbers. The nonzero row `R(z)M(z)` has degree at most
`D+1` and splits uniquely as

    R(z) M(z) = R_0(z^2) + z R_1(z^2).

Each child has maximum degree at most `floor((D+1)/2)`. Substitution and the
disjoint even/odd coefficient supports imply

    R_0(z) A(z) = R_1(z) A(z) = 0.

At least one child is nonzero. Minimality therefore gives
`D <= floor((D+1)/2)`, hence `D <= 1`.

It remains to exclude degree at most one without appealing to any unbounded
factor search. Write `R_j(z) = u_j + z v_j`. The coefficient equations at
indices `0,1,2,3,4,6,7,8` use only the source prefix

    1, 2, 2, 3, 2, 3, 1, 4, 2.

In the coordinate order `(u_1,u_2,u_3,u_4,v_1,v_2,v_3,v_4)` these eight
equations have the exact matrix recorded in `mahler_exact_audit.json`, whose
determinant is 1. Thus all eight unknowns are zero. This contradicts the
choice of R, proving polynomial independence. Clearing a common nonzero
denominator proves independence over Q(z).

The supplied replay script generates the prefix directly by applying the
stated substitutions, computes the substitution determinant symbolically,
and checks this 8-by-8 determinant using exact integer/rational arithmetic.
The infinite minimal-degree descent above is the proof; the finite rank
calculation is only its completely specified terminal case.

## Inhomogeneous and shifted forms

Because the four indicators partition every index,
`sum_j A_j(z) = 1/(1-z)`. Consequently

    R(z) A(z) = S(z)

for rational row R and rational function S holds if and only if every
coordinate of R equals `(1-z)S`. The forward implication follows by
subtracting that multiple of the all-ones row and using rational
independence. The reverse implication is the displayed sum identity.

For shift k, let U be the four-component prefix polynomial and let
`B(z) = z^(-k)(A(z)-U(z))`. If `R B = 0`, then `R A = R U`. The preceding
inhomogeneous characterization makes R a scalar multiple `c(z)` of the
all-ones row. But `sum_j B_j=1/(1-z)`, so `R B=c/(1-z)=0` forces c=0.
Thus rational independence also holds after every shift. Applying the sum
identity again gives the same inhomogeneous characterization for B.

Let `F = A_1 + 2A_2 + 3A_3 + 4A_4`. If a constant letter coding g satisfies

    sum_j g_j A_j = T(z) F + S(z),

then `g_j = j T(z) + (1-z)S(z)` for all four j. Subtracting any two distinct
coordinates forces T to be constant; g must be an affine function of j.
This rigorously rules out recovering an individual indicator through a
fixed same-scale rational linear filter of F, even with rational correction.
It does not rule out finite-window-dependent, nonlinear, or polyphase methods.

## The unresolved implication

For a scalar singular Hankel matrix of order d+1, a reversed kernel vector
gives polynomials Q and P with `deg Q <= d`, `deg P < d`, and

    ord_z(Q F_k - P) >= 2d+1.

The proposition excludes an **identically zero** nontrivial rational relation;
it does not bound this order by 2d. That quantitative gap is precisely why
the proposition cannot be promoted to a solution of the cash-prize problem.

## Verification status

- Exact symbolic determinant and integer minor: passed, replay exit 0.
- Mathematical minimal-degree proof: independently checked as above.
- Lean proof of this power-series proposition: not supplied.
- Full scalar conjecture, official checker, submission, canonical acceptance,
  and prize recognition: not established by this artifact.
