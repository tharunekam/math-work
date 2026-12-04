# Finite iterations of fixed odd-core substitution flatten

This addendum strengthens the scope of `ODD_BLOCK_AMPLIFICATION_BOUND.md`
for repeated applications of the **same** block operation. No intervening
normalization, arbitrary graph edit, or cross-block gauge is allowed.

Start with a base H on Q_n. In one stage replace original axis i by
an independent block with fixed internal signing `sigma^(i)`, using
the parity projection and product sign from the preceding note. A
singleton identity block has one positive edge. Every nontrivial core
has odd sign product on every one of its coordinate faces.

## Two substitution layers compose exactly

Now replace each coordinate `(i,a)` by its own block with internal
signing `rho^(i,a)`. Denote these bottom-level block variables by
`z_(i,a)`, their parities by `p_(i,a)`, and by `p_i` the vector of these
parities for fixed i. The final sign on a descendant edge `(i,a,b)` is

\[
\tau_i(\operatorname{parity}(p_1),\ldots,
       \operatorname{parity}(p_n))\,
\sigma^{(i)}_a(p_i)\,
\rho^{(i,a)}_b(z_{i,a}).
\]

The parity of `p_i` is simply the total parity of all final descendant
bits of original axis i. Define their composite core signing by

\[
\widehat\sigma^{(i)}_{a,b}(z_i)
=\sigma^{(i)}_a(p_i)\rho^{(i,a)}_b(z_{i,a}).
\]

It is fixed and depends only on the descendants of i. Its face signs
are odd. For two coordinates inside one bottom subblock, the parent
direction-a sign is constant as that subblock varies, because it is
invariant under flipping its own parity bit. The face product is then
the odd child product. For two distinct subblocks, the child sign from
each edge direction appears twice and cancels, leaving exactly the
odd parent-core face product. The same statements hold when a relevant
block is a singleton, with the corresponding type of face absent.

Thus the two layers are exactly **one** substitution on the original
base with the composite cores. Induction flattens any finite number of
layers. Intermediate coordinate permutations do not defeat this if
the descendants are tracked under relabeling. An operation that changes
the signed graph between stages in a way depending jointly on distinct
original blocks need not preserve the factorization.

## Linear bound for the whole finite iteration

Suppose the final graph is square-free. The final composite signing of
each nontrivial original block is odd, so the original compatibility
criterion and pairwise orthogonality argument apply directly. If the
initial base satisfies `D_base<=0`, then for final dimension n_f,

\[
\boxed{\quad D_{\rm final}\le 2^{n_f} n_f.\quad}
\]

This uses the arbitrary-signed-mean bound in the preceding note. It
does not require each intermediate base to have nonpositive D. If all
nontrivial **composite** signed means are at least one, the stronger
constant `D_final<=2^(n_f) n_f/8` follows. Positivity of all individual
stage means at level one or above does not alone imply that composite
mean hypothesis.

Indeed, if the parent core has direction-specific signed means
`mu_a=E sigma_a`, and the child blocks have signed degree means
`lambda_a`, the composite signed mean is

\[
\widehat\lambda=\sum_a\mu_a\lambda_a.
\]

The equality follows by conditioning on the parity vector; the signed
degree of a child has the same mean on its two parity classes. A useful
sufficient condition for `widehat_lambda>=1` is `sum_a mu_a>=1`,
all `mu_a>=0`, and all child `lambda_a>=1`. The sign condition on
individual directions matters.

## Explicit caution for the stronger constant

On Q4 start with the canonical odd signing
`sigma_i(x)=(-1)^(sum_(j<i)x_j)` and apply a vertex gauge equal to -1
only at integer vertex 2. Its direction-specific signed means are

\[
(3/4,-1/4,1/4,1/4),
\]

so the parent signed degree mean is one. Substitute a regular odd Q4
core of signed mean two into its second direction and leave the other
three as positive singletons. The composite Q7 core is still odd, but
its signed mean is

\[
3/4+2(-1/4)+1/4+1/4=3/4<1.
\]

This example disproves automatic inheritance of the composite mean
assumption. It is not a counterexample to the general linear bound or
to the stronger numerical constant in every individual instance.
