# Erdős 1052: full finiteness target

## Exact target and claim

Prove that the set of positive unitary perfect natural numbers is finite, exactly as pinned in FormalConjectures.ErdosProblems.«1052». The root is claimed by w36. Existing descendant work is independently owned and is not part of this claim.

## Definition and equivalent arithmetic

A proper unitary divisor is a positive divisor d<n with gcd(d,n/d)=1. A positive n is unitary perfect when those divisors sum to n. For n=∏ p^e over its complete prime-power components, the corresponding complete unitary divisor sum is ∏(p^e+1). Thus perfection is equivalent to ∏(p^e+1)=2n. This identity must be established without using sorry-bearing upstream lemmas.

## Initial proof decomposition

1. Build a sound unitary divisor API: membership, complement involution, complete divisor sum, coprime multiplicativity, and prime-power evaluation.
2. Independently prove a finiteness theorem for a fixed number of factors satisfying a rational product equation. A concrete recursive bound would make the remaining global obligation precise.
3. Review primary literature and the existing root brief for a genuine unconditional structural bound, or identify a sound new route. Repeated-prime supplier constraints are useful only within their explicit hypotheses.
4. Connect the exact upstream definition to the arithmetic and cardinality lemmas, then discharge the uniform bound. The root is not complete until this final obligation is proved.

## Known obstruction

A bounded enumeration or a result for a fixed number of prime factors does not prove the root. The present literature/brief does not supply a general bound on the 2-adic exponent or on the number of prime-power components. No descendant result, conditional theorem, numerical certificate or source report is counted as root completion.

## Verification and checkpointing

The initial Target.lean contains exactly one research sorry. Helper files must compile with zero sorry/admit/custom axioms and have independent axiom reports. Only a complete integrated exact theorem will be run through the canonical official checker and submitted. Every proved helper or substantive dead-end is immediately committed to the w36 branch. All root verification/publication status stays explicit.
