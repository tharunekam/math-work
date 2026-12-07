# Sparse triangular inputs and their remaining integer-square condition

There are infinitely many triangular integers whose nonzero decimal digits occur only at even-numbered places, counting from zero at the units digit. Within the construction below, the second triangularity condition becomes one explicit integer equation. Every fixed modulus admits infinitely many candidate inputs. Whether infinitely many of the outputs are triangular **as integers** remains open. [Original sequence](https://oeis.org/A087597) · [Previous archive receipt](polynomial-publication-receipt.json)

## The exact integer equation

Take a nonempty finite set \(S\) of nonnegative integers whose unordered pair sums, including repetitions, are distinct. Such a set is called a Sidon set. Write \(F=\sum_{s\in S}100^s\) and \(B=100^{\max S}>1\). The input \(m=T_{2F}=2F^2+F\) has base-100 digits at most five, because a diagonal pair contributes two, an off-diagonal pair contributes four, and membership in \(S\) adds at most one. Its odd decimal places therefore all contain zeroes. The choice of \(S\) can vary without bound. [Construction and norm proof](fresh-positive/sparse-even-digit-norm.md)

For any integer of this decimal shape with units digit \(a_0\) and highest digit \(a_k\), counting the contribution of each digit to its two neighboring differences gives \(10D(m)=11m-a_0-10a_k10^k\). Here \(a_k=2\) and \(10^k=B^2\). When \(0\notin S\), a triangular output would require a square congruent to seven modulo eleven, which is impossible. When \(0\in S\), put \(x=4F+1\) and \(u=4(F-B)+1\). The output is triangular exactly when some positive odd integer \(y\) satisfies
\[
  11x^2-10y^2-160B^2=25,
  \qquad\text{equivalently}\qquad
  (4B+11u)^2-10y^2=110u^2+25 .
\]
The support restriction and the relation \(x=4F+1\) are part of this equivalence. [Independent norm reduction](independent/sparse-even-digit-norm-review.md)

For each fixed \(\epsilon>0\), only finitely many successful units-present pairs can have \(u\le B^{1/3-\epsilon}\). The proof applies the subspace theorem at the real place and at the primes two and five. Its product estimate is \(O(u^3/B)\). On an infinite successful subsequence satisfying this bound, \(y/B\to4/\sqrt{10}\), which rules out each of the finitely many possible rational linear relations. The proof gives no last exceptional input and permits supports with a penultimate power comparable to or larger than \(B^{1/3}\). [Large-gap argument](fresh-positive/sparse-even-digit-norm.md) · [Independent review of the estimate](independent/sparse-even-digit-norm-review.md)

## What the modular tests allow

**For every fixed positive integer \(M\), there is a single residue \(y\bmod M\) such that infinitely many distinct units-present Sidon inputs satisfy \(8D(m)+1\equiv y^2\pmod M\).** Write \(M=NM'\) with \(N\) supported on two and five and \(M'\) coprime to ten. Choose \(L>0\) so \(100^L\equiv1\pmod{M'}\) and \(10N\mid100^L\). For every positive multiple \(r\) of \(M'\), use the support
\[
       S=\{0\}\cup\{L(2^i+1):1\le i\le r\}.
\]
The parity of the unscaled sums distinguishes a sum with zero from a sum of two positive members; uniqueness of binary pair sums handles the latter. For these inputs \(8D(m)+1\) is nine modulo \(M'\) and twenty-five modulo \(N\). The Chinese remainder theorem gives a square root modulo \(M\). The same residue works for the whole constructed family at this fixed modulus. The choice of modulus determines the spacing and may change the inputs and the residue. A finite collection of modular tests can be met together by taking its least common multiple. [Congruence construction](fresh-positive/sparse-norm-local.md) · [Independent local review](independent/sparse-norm-local-review.md)

The homogeneous form \(11x^2-10y^2-160B^2\) has no nonzero rational zero. Reducing a primitive integral zero modulo eleven would force \(y^2\equiv6B^2\), then force all three coordinates to be divisible by eleven. Consequently the level equation with right side 25 has no nonconstant triple of rational **polynomials** in a common parameter. Such a triple would yield a nonzero rational zero in its highest-degree coefficients. Constant rational points do exist. [Proof and scope](fresh-positive/sparse-norm-local.md)

The remaining construction problem is to produce unbounded units-present Sidon inputs and, for the same inputs, positive odd integers satisfying the exact level equation. Passing each fixed congruence leaves this integer equation to solve. The original A087597 infinitude question remains open. The full-root, new Lean run, official check, publisher-ready proof and canonical upstream merge flags are false. [Exact new paths](norm-frontier-allowlist.txt) · [Content manifest](norm-frontier-manifest.json)
