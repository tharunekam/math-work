# Independent review of the completed-kernel packet

Verdict: **PASS within the stated ordinary-mathematics scope**.

Reviewed source: `FULL_POWER_HALF_KERNEL_AND_CONE_OBSTRUCTIONS.md`, SHA256
`312ee420cd7d764c90e5c802d8c48b5c3a90d5d17e41ccb43a1ebdf370f9510e`.
Reviewed addendum: `schur-family-addendum/ALL_INDEX_SCHUR_OBSTRUCTION.md`,
SHA256 `bc77b534b2d321ae9fdc330f3ab459600c9efe7b632b2ccf0175399c7f6ff09f`.

The root reviewer did not originate these kernel or character results. The
reviewer checked the author's proposed all-index addendum and then its frozen
bytes. No author source was modified. The independent arithmetic imports no
author module.

## The full model and its exact anti-diagonal

For squarefree d, the constant-one binomial powers give
\(G_d^2=R_d+R_d^{-1}-2=2H_d\). Reversing the orientation of C changes
the sign of G, so its coefficient products are unchanged. The Bernoulli
probability is exactly \(1/(dD_N)\).

The decomposition \(m=a\,\operatorname{rad}(m)\) is unique. For a degree-n
contribution, the nonzero pairs are exactly \(a\mid n\), squarefree d,
and \(\operatorname{rad}(a)\mid d\). Their weight is \(1/(adD_n)\).
The exponent bound \(v_p(a)+1\le v_p(n)+1\) shows that these pairs occur
in the actual modulus \(n\Pi_n\), while every omitted higher dilation
has zero coefficient. This verifies the full-power formula and its
forced-prime probabilities.

For a finite set of indices, adjoining primes above their maximum degree
does not change any G coefficient or divisibility indicator. The kernel
therefore has consistent finite cutoffs. Its displayed feature vectors
give positive semidefiniteness, because the indicator squares to itself.
Expanding each zero-constant square and collecting \(a\mid i,n-i\)
then proves exactly
\[
e_n=\frac12\sum_{i=1}^{n-1}\Gamma_{i,n-i}.
\]
A positive semidefinite matrix need not have a nonnegative anti-diagonal
sum. The report does not infer that implication.

## Positive diagonal and the conditional quarter criterion

The empty-small-prime event has probability \(1/D_m\), even when the
ambient cutoff is larger. On it \(G_1=-x(1-x)^{-1/2}\). This gives
the first stated diagonal lower bound. The distinct dilation \(a=m\)
has the forced-prime probability \(\prod_{p\mid m}(p+1)^{-1}\)
and \(g_1^2=1\). It gives the second bound. The exception m=1 correctly
prevents counting that same term twice. Dropping positive off-diagonal
terms proves the signed residual budget, not an unconditional positive
bound for the complete coefficient.

For odd d, \(R_{2d}(x)=R_d(-x)^{-1}\), hence
\(G_{2d}(x)=-G_d(-x)\). Separating the exact power of two in the
dilation gives the report's equation (8), including every sign and
factor \(1/(3\,2^v)\). Direct subtraction gives
\[
\Gamma_{2i,2j}-\Gamma_{ij}/2=A_{2i,2j}-A_{ij}/3.
\]
For \(B=\Gamma-A/3\), the recurrence in the report follows. At the
base with no common factor two, B is zero for mixed parity and
\(2A/3\) for two odd indices. Thus the stated entrywise positivity
and quarter conditions suffice. They are not proved by this review.

## The matrix-order obstruction

Through degree four every odd squarefree core has
\(g_1=-1,g_2=-1/2,g_4=-5/16\). Prime three can change \(g_3\),
but its first-order substituted change has zero contribution to \(g_4\).
There is no nontrivial odd dilation in the relevant gcds.
The two finite matrices are therefore the rank-one matrices displayed
in the source. The vector (5,-8) has energy 1 in the original matrix
and 0 in the doubled matrix. This disproves every positive Loewner
domination constant. The quarter-difference determinant is
\(-1/1024\). It does not disprove the weaker entrywise inequalities.

## The character obstruction, including every n>=3

At degree four I separately evaluated the literal Ramanujan divisor sums
over d dividing 6 and d dividing 24, each with normalizer 2. The three
included cycle types have moments (1,1,1/4) and (1,5/3,1/4), respectively.
The elementary S4 character descriptions in the source give exactly
\[
\mathfrak F_4^{\rm sf}=(s_4+s_{22}+s_{1111})/4,
\]
and the full coefficients
\[
(1/3,\,-1/12,\,5/12,\,-1/12,\,1/3)
\]
in the listed irreducible order. The squarefree input is Schur-positive,
and the actual prime-power completion leaves that cone. Its trivial
coefficient remains \(e_4=1/3\).

The addendum's local sum is exact. For \(t=v_p(m)\), the exponent
t+1 term is \(p^{t-1}\), and all higher terms vanish. Summing the
geometric middle terms and dividing by \(1+1/p\) gives
\[
\frac{p^{t+1}+1}{p+1}.
\]
The actual even-degree modulus contains every required branch, including
the extra allowed but vanishing branch at prime two. At n=2m>=4
the value at (m,m) is therefore strictly greater than the identity
value 1. For odd n>=3, the identity value is zero because that cycle
count is omitted, while the type (1,n-1) has positive moment
\(\prod_{p\mid n-1}(p+1)^{-1}\). A nonnegative real combination of
irreducible characters obeys \(|f(g)|\le f(1)\), by the character
dimension bound. Both cases contradict that necessary condition.
The all-index Schur obstruction is proved symbolically, not inferred
from degree-four computation.

This rules out a sufficient positivity cone. It does not imply a
negative trivial-character coefficient or a negative catalogue term.

## Independent exact stress replay

`ROOT_verify_complete_operator.py` (SHA256
`3bbcb38566f64bbdcf18df27bb904743305a7d2b0b5d84b9d5d01579951b8f5c`)
builds the literal finite Euler products, then uses algebraic square-root
and reciprocal recurrences after substituting 4x. The author used an
exponential recurrence. The replay uses 32 cores from
\(\{2,3,5,7,11\}\), whereas the author used 16 cores through 7.
All 27 primes through 106 remain in the probability denominator.

The two short indices are smaller than every outside prime, so their
coefficients are fixed within each core. This justifies averaging only
the long coefficient in each product. The forced-2 indicator is
retained without renormalizing the core probabilities. Only a=1,2
can divide gcd(4,102).

Both contributions reproduce the frozen fractions exactly, including
the negative a=2 correction and the positive completed sum. The replay
also verifies the stated degree-four moments, character coefficients,
matrix energies, and all frozen input hashes. Its result is
`ROOT_COMPLETE_OPERATOR_REPLAY.json`, SHA256
`895c8a79ec697ae0a67c81993d02c34ab1408b7fba3dae6dba15096d2a5a4f2f`.

No complete e106, additional kernel entry, coefficient interval,
or Lean proof was computed. The reviewed ordinary identities, cone
obstructions, and single stress value do not establish all-index
nonnegativity, novelty, or official catalogue closure.

