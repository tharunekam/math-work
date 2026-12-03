# Independent cyclotomic coefficient bridge review

Verdict: **PASS for ordinary mathematics, exact public scope and all three literal guards**. Pinned native elaboration of this bridge remains pending. Reviewer `/root/github_triage` did not author or edit the bridge. Project scope is `tharunekam/open-math-agents`.

## Frozen inputs and reviewer role

Source `CyclotomicCoefficientBridgeTail.lean`: SHA256 `d7a7afb581bfc0e4b68136106aa1f3ce91d809332e9dcb2b30a0a732a87cdb6c`, 9,759 bytes, Git blob `712cca2c4f7b9baca7d5af9334a5f8c20535d96b`.

Guard `CyclotomicCoefficientBridgeGuard.lean`: SHA256 `8caf3f610d233c671da18d8e4f8744f34e737427f24bf177b93a1bed6e920220`, 1,621 bytes, Git blob `eb7b5e2bb436b3249a3c240bf32a29f12308d357`.

Manifest entries, interface and exact source/guard bytes were checked. This reviewer authored the separate geometric-inverse dependency, whose independent review belongs to `/root`. This report independently checks the new bridge and its use of that public interface; it does not self-certify that dependency.

## Statement and complete argument

Write F_d for the constant-one cyclotomic normalization, changing only index one to 1-X; nu_d(e)=mu(d/e) when e divides d and zero otherwise; and P(n,e,z)=sum from j=0 to n of factorCoeff(z,j) X^(e*j).

The strongest endpoint is universal in positive d and natural k<=n: the degree-k coefficient of F_d equals that of the product of P(n,e,nu_d(e)) for e=1,...,n. The exact source indices are i:Fin n with e=i+1, and j:Fin(n+1). A second endpoint gives ordinary Phi_d at degree n>=2. The pair endpoint gives the coefficient of ordinary Phi_d+Phi_(d*q), for positive d, n>=2, prime q>n and q not dividing d, as the coefficient of the sum of products with exponents nu_d(e) and -nu_d(e). None of these coefficient identities is a hypothesis.

The normalized unit identity supplies the exact finite divisor product in integral power series. Each divisor e is positive. Its Mobius exponent is one of -1,0,1; the source correctly reorders the pinned lemma's 0/1/-1 disjunction. Every integer power is explicitly formed in the unit group before coercion to power series. The reviewed per-factor coefficient table therefore applies without changing coefficient rings or assuming a reciprocal identity.

For e<=n the truncated polynomial factor agrees through degree n. For e>n the low coefficients agree with one: the constant term is one; for positive k<=n<e, divisibility e|k is impossible. The proof explicitly separates k=0 before using the positive-dividend divisor bound. It permits arbitrary integer z in this cutoff observation because only factorCoeff(z,0)=1 matters. Finite-product coefficient transport then gives agreement of the entire products, using only coefficients at degrees no larger than the requested degree.

At exponent zero the finite factor is exactly the polynomial one. The proof isolates j=0 and kills every other summand. Hence omitted elements of Icc(1,n) that are not divisors of d may be inserted as unit factors. The filtered divisor set is a subset of Icc(1,n); an omitted interval element that did divide d would belong to that filter. This proves the exact product-extension equality with the correct direction. It does not merely assume that discarding factors preserves coefficients.

The map i to i+1 bijects Fin n with Icc(1,n). Membership and injectivity use the natural bounds; e-1 is a valid inverse because 1<=e<=n. This retains both endpoints and excludes part zero. When n=0 both products are empty; no nonempty-family hypothesis enters. This yields exactly the finite grid used by the earlier weighted parity theorem.

For ordinary coefficients the sole normalization exception is d=1, where both 1-X and X-1 have zero coefficient at n>=2. The degree restriction is retained. For the pair identity, each part satisfies 0<e<=n<q, implying q does not divide e. The accepted extended-Mobius sign lemma, with q prime and q not dividing d, gives nu_(q*d)(e)=-nu_d(e), including off-divisor cases. Multiplication commutativity gives d*q. Applying the ordinary identity at both positive indices and substituting the flip in each factor proves the literal pair formula. The minus sign acts on the exponent, not on the whole coefficient table.

## Boundary and guard review

The normalized endpoint includes cutoff zero and every lower degree. The ordinary endpoint deliberately excludes degrees zero and one. Divisor positivity prevents division by zero in the factor argument. Multiplicities include j=n. The arbitrary positive cyclotomic index is not restricted to even, squarefree or prime indices.

Exactly three raw examples repeat the complete coefficient expressions, root-qualified custom functions and original factor table, and all hypotheses. The pair guard contains actual Polynomial.cyclotomic d and Polynomial.cyclotomic(d*q), not an abstract bridge predicate. The guards add no coefficient identity, extra assumption, import, namespace change or print command.

## Pinned primary API evidence

Targeted reads used Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`:

- `Mathlib/NumberTheory/ArithmeticFunction/Moebius.lean`, blob `9e6355da4e175f7ff3e135958b96c592633d47bd`, confirms moebius_eq_or order 0/1/-1.
- `Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean`, blob `b7faa997208659115d93cbefa5faca923d861a09`, confirms prod_filter and prod_subset directions and extra-factor condition.
- `Mathlib/Algebra/BigOperators/Group/Finset/Defs.lean`, blob `0acacafe6e597bbde7cd7e354b1c6d107d37bb59`, confirms prod_bij obligation order.

Exact source base: https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib . These are public mathematical dependency citations, not new executable project destinations.

The corrected coefficient dependencies must be used: root coefficient transport eabfb3c1..., geometric inverse 2bb77244..., and normalized units bc63dcc1.... Current documentation is not a substitute for the pinned compiler. This review found no new API mismatch in the inspected signatures.

## Scope

This derives the actual cyclotomic-to-finite-grid identification from preceding proofs, without postulating it. Integration under the weighted divisor sum, normalization and small-index treatment remain separate. This bridge has no accepted kernel receipt yet, and this report claims no full integrality conjunct, nonnegativity theorem, catalog-target acceptance or novelty. No numerical scan or compiler run was performed by the reviewer.
