# Finite coefficient expansion

These two proposed lemmas expand an actual product of finite monomial sums and
extract its degree-n coefficient. The indexing set is the finite set of all
bounded multiplicity functions; the degree condition selects the partitions.
The second lemma pairs two such products over the identical index set.

This is a generic coefficient identity over the integers. In the intended
application take occupied part sizes as weights, bound multiplicities by n,
and use w07's factorCoeff table at the positive and negative extended Möbius
exponents. A further proof must identify the truncated products with the
cyclotomic pair and remove zero-multiplicity entries when applying the
partition-parity theorem. Neither obligation is assumed proved here.

The proof uses the distributive identity Fintype.prod_sum, finite monomial
multiplication, and coefficient extraction. It covers empty index types, zero
weights, and a zero multiplicity bound without additional hypotheses. The
guards repeat the literal polynomial and finite-sum statements, with no custom
definition hiding either side.

Current status: mathematical source prepared; native Lean verification pending.
Project repository is exclusively tharunekam/open-math-agents. This module
does not count as a completed catalog target and makes no novelty claim.

Primary API references consulted (actual pinned compilation is still required):

- https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/BigOperators/Ring/Finset.html#Fintype.prod_sum
- https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Polynomial/Basic.html#Polynomial.monomial_mul_monomial
- https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Polynomial/Basic.html#Polynomial.coeff_monomial_apply
- https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Polynomial/Coeff.html#Polynomial.lcoeff
