# Independent review of the linear modulus improvement

**PASS, with no requested changes.** I reviewed the complete frozen source
`target-analysis/LINEAR_MODULUS_PRIME_FILTER_LOWER_BOUND.md`, SHA256
`a7792788c503fa1681cd936067682c56cd0001bf9534a43deea59ad0a3f30370`
(8,194 bytes), and verified the hashes of all three stated dependencies.
This is an ordinary mathematical review; no scan or compiler was invoked.

## The cyclic-group argument

For a nonempty proper subset \(A\) of \(\mathbb Z/M\mathbb Z\), adding
a unit \(u\) must enlarge \(A\cup(A+u)\). Otherwise translation and
equal cardinalities imply \(A+u=A\); the additive orbit of any element
then fills the entire group because \(u\) is a unit. Starting from
\(\{0\}\), at most \(M-1\) such strict increases suffice. The lemma
therefore holds for composite moduli and repeated units as stated.

## Both progression injections

For odd \(p\), the weights \(p^{i+1}\) are units modulo a coprime
modulus. Their subset sums occupy only digit positions one through
\(M-1\). The block lies below \(p^M\), has zero carry cost, and has
\(v_p(2b+1)=0\) because its units digit is zero. This includes \(p=3\)
and absorbs a carry arriving from the lower block. The stated target
residue, deterministic least-block selection, exact quotient valuation,
recovery modulo \(p^d\), and penalty \(B=M\) are correct.

For binary moduli, the two finite sums use complementary subsets of
\(\{0,\ldots,\Delta-1\}\), so exactly one bit is present in each
disjoint pair. Switching pair \(i\) changes the residue by \(4^i\).
Those are \(M-1\) units modulo odd \(M\), so the blocks cover every
residue while retaining exactly \(\Delta=M-1\) one-bits. Their height
is below \(2^{2\Delta}\).

Multiplying the original endpoint by \(2^\Delta\) raises its exact
binary valuation by the same amount as the added block raises the
quotient's popcount. The quotient remains odd, and exact division by
\(2^\Delta\), followed by reduction modulo \(2^d\), recovers the input.
The height bound is \(2^{d+3\Delta}\). Together with the identity map
at \(M=1\), this proves the uniform bound \(B\le3M\).

## Quantitative consequence

The source correctly uses
\[
d=\lfloor\log_p(X+1)\rfloor-3M\ge d_{L,p}
\]
to obtain the modulus-uniform bound
\[
\frac{c_{L,p}}{\lambda_p}(X+1)^{\sigma_p}\lambda_p^{-3M}.
\]
The unchanged forcing modulus estimate \(M_Y\le C_L16^Y\), combined
with the new cutoff
\[
\widetilde Y(X)=\max\!\left\{2,
\left\lfloor\frac{\log\log X}{2\log16}\right\rfloor\right\},
\]
gives \(M_Y\le C_L\sqrt{\log X}\) eventually. Thus the displayed loss
\(\exp(-3C_L\log\lambda_p\sqrt{\log X})\) is correct. The height
gate holds eventually because this digit penalty is \(o(\log X)\).

Selecting a fixed maximizing prime and applying the unrestricted upper
bound proves the logarithmic exponent \(\sigma_L\). The endpoint-cutoff
corollary uses only \(\widetilde Y(n)\le\widetilde Y(X)\). It does not
require the count with a common height cutoff to be monotone.

The exact claim is an improved growing-cutoff lower bound, with failure
at a prime below \(L\). It does not assert a uniform positive
\(\Theta\)-constant, control all larger primes, establish full governor
runs, or produce an aligned R4 endpoint. All earlier sources and the
formal-helper count remain unchanged.
