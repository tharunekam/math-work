# One missing index after an adjacent exceptional pair

For every finite set S of nonnegative integers and every u ≥ 0,

  sum over I in S.powerset of |I|! times product over i in I of 2^(i+1)

differs from the analogous sum for T = {u,u+1,u+3} with coefficient
3.ascFactorial |I|. The ordinary set S has arbitrary cardinality and largest
index. This is an infinite family within the registered W403 adjacent-support
problem, whose general case remains open.

The catalog statement and its reduction ancestry are credited to
@kamijyojapan. This packet uses W403's independently kernel-checked
`exact_next_weight` lemma from commit
41e2cad6bc43d0543101fbe41270da1d102c63f0.

## Exact forced weights

For a finite list of weights A, write W_d(A) for the sum of the elementary
symmetric functions weighted by the rising factorial d(d+1)…(d+k−1).
Inserting a weight w changes every row by
W_d(A ∪ {w}) = W_d(A) + d w W_(d+1)(A).

Set R = u+1 and M = 2^R. The exceptional target is
N = 1 + 33M + 312M² + 960M³.
At an ordinary prefix q, the next inserted weight has exponent
v₂(N−q₁), because its coefficient q₂ is odd and all later dyadic weights
have larger exponents. The cited kernel lemma states this fact for every
finite increasing continuation.

Suppose R ≥ 3 and put M = 8K. Starting from q₁ = q₂ = 1, the first
difference is M(33+312M+960M²), so the first weight is M.
After inserting M, the difference is

  N−(1+M) = 32M(1+78K+30M²).

The parenthesized integer is odd, so the second weight is 32M.
For this two-weight prefix,

  q₁ = 1+33M+64M²,
  q₂ = 1+66M+192M²,
  N−q₁ = 8M²(31+120M).

Thus the third weight is 8M². Its addition overshoots N, since

  q₂−(31+120M) = 192M²−54M−30
               = 108+330z+192z² > 0, where M=1+z and z≥0.

Every further insertion increases the ordinary row. Equality is impossible.

## Small translates

The exact finite decoder rejects R=0,1,2. The formal R=0 case has an even
target and every eligible ordinary row is odd. For R=1, the target is 8995
and the forced exponents 1,5,7 produce ordinary value 58147. For R=2, the
target is 66565 and forced exponents 2,10,13 produce ordinary value
218186757. The canonical statement uses R≥1.

## Verification state

`verify_gap_triple.js` uses exact BigInt arithmetic. It reconstructs each
polynomial identity, proves the overshoot polynomial has positive constant
coefficient and nonnegative remaining coefficients after M=1+z, and
replays the conservative decoder for the three small cases. Its exact
output is in `verification.json`.

`GapTriple.lean` formalizes the argument over the already checked native
decoder. `CatalogGapTriple.lean` supplies the original Finset-powerset
statement. These new Lean files await kernel replay. The successful
predecessor checker is
https://github.com/tharunekam/math-work/actions/runs/47581544441.
