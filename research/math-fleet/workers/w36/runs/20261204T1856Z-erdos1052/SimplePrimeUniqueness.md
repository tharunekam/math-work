# Uniqueness of a simple odd-prime set from its abundance

## Completed theorem

The standalone file `SimplePrimeUniqueness.lean` proves the exact natural-number statement:

```lean
theorem odd_prime_sets_eq_of_abundance_eq (s t : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ Odd p)
    (ht : ∀ p ∈ t, p.Prime ∧ Odd p)
    (heq : (∏ p ∈ s, (p + 1)) * (∏ p ∈ t, p) =
      (∏ p ∈ t, (p + 1)) * (∏ p ∈ s, p)) : s = t
```

All declarations are in namespace `UnitaryPerfectResearch`. The cross-product equation is equality of the abundance ratios ∏(1+1/p), expressed entirely in natural numbers.

The corollary `odd_prime_abundance_solutions_subsingleton A B hA` proves that, for A>0 and arbitrary natural B, at most one finite odd-prime set s satisfies

```text
A · ∏ p∈s (p+1) = B · ∏ p∈s p.
```

`finite_odd_prime_abundance_solutions` gives finiteness of this set of representations without any cardinality bound on s.

## Proof

1. If r is an odd prime and q≤r is odd, then r cannot divide q+1. Otherwise the positive multiple q+1 of r lies below 2r, forcing q+1=r, contrary to their parities.
2. Suppose every prime in s∪t is at most r and r∈s. The cross-product equation makes r divide ∏(p+1) over s times ∏p over t. Step 1 excludes every successor factor over s. Primality then forces r to divide a prime in t, which must equal r. Thus r∈t.
3. Erasing the same positive r from both sets preserves the cross-product equation, by cancelling the common nonzero factor r(r+1).
4. Induct on a common natural upper bound N for all primes in both sets. If N occurs in one set it occurs in both, and erasing it reduces the bound. If it occurs in neither, reduce the bound directly. At bound zero both sets are empty.
5. Every pair of finite sets has the common bound (s∪t).sup id, completing the unrestricted finite-set theorem.

For the fixed-rational corollary, multiply each set's balance equation by the other set's denominator and cancel the common positive coefficient A. The main injectivity theorem then applies.

This is the maximum-prime argument from GlobalStrategy.md formalized through induction on a common bound, so no separate intersection-cancellation infrastructure is needed.

## Verification

`SimplePrimeUniqueness.receipt.json` contains the exact checked source hash, compiler command and identity, pinned dependency commits, complete stdout/stderr and exit status.

The final source was compiled with `lean -DwarningAsError=true` under Lean 4.33.1. All seven declarations have transitive axioms contained in propext, Classical.choice and Quot.sound. There are no sorry, admit or custom axioms in the source.

The source is self-contained and imports only installed Mathlib modules.

## Scope

This proves uniqueness of the simple odd-prime part when its required abundance is fixed. It applies to fixed binary exponent a and fixed repeated prime-power background c once the corresponding balance equation has been established.

It does not prove existence of a representing set. It does not bound a, the repeated part c, or the number of possible fixed backgrounds. Taking a union over unbounded backgrounds does not follow from this injectivity result. The complete Erdős 1052 finiteness theorem remains a separate open obligation.

