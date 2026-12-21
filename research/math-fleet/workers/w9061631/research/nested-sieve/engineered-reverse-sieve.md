# Choosing reverse divisors with large stabilizer index

For every fixed k≥1 and ε>0 there exist k fixed positive divisors d≡4 modulo 5 such that the primes p≤X, p≡1 modulo 5, admitting no reverse witness at any of these d satisfy

    count = O_(k,ε)( X / (log X)^(1+k(1−ε)) ).

Here a reverse witness means a positive multiplier s with d | sp+1 and 5s | p+d. The chosen divisors are independent of p and X. The estimate concerns the number of exceptions and does not claim the absence of every exceptional prime.

## An obstruction to an elementary two-group quotient

Retain the notation of [the stabilizer argument](reverse-divisor-stabilizers.md). For an input class a coprime to d, the residue of the full cofactor y=(p+d)/5 is a/5 in the unit group G. The forbidden class is c=−1/a. Their product is −1/5, independent of a. The full divisor y is attainable, so y belongs to its divisor-residue set A whereas c does not. As A is a union of cosets of its stabilizer H, the images of y and c in G/H differ.

Suppose −5 is a square modulo d. Then −1/5 is a square as well, by division by 25. In a quotient of exponent two every square is the identity and every element is its own inverse. The two images of y and c would consequently coincide. Such a stabilizer quotient is impossible for every reduced input class.

## Construction

Fix B>5. Choose two different primes u,v, each congruent to 7 modulo 20 and to −1 modulo each odd prime ℓ≤B other than 5. These form a reduced congruence class by CRT, so Dirichlet's theorem supplies arbitrarily many choices. Both u and v are 3 modulo 4 and 2 modulo 5. Quadratic reciprocity gives the Legendre symbols (−1/u)=−1 and (5/u)=(u/5)=−1, and similarly for v. Thus −5 is a square modulo d=uv. Also d is 4 modulo 5.

The group of units of d is a product of cyclic groups of orders u−1 and v−1. Its Sylow 2-subgroup has exponent two because both numbers have 2-adic valuation one. No odd prime ℓ≤B divides either order: for ℓ≠5 both primes are −1 modulo ℓ, and for ℓ=5 both are 2 modulo 5. Therefore any quotient of index at most B must be a 2-group of exponent at most two. The previous obstruction rules it out. Hence each admissible stabilizer has index exceeding B, uniformly in p.

Choose 2k different primes in that congruence class and pair them. For the k resulting divisors, every stratum of the arithmetic large sieve has dimension at least 1+k(1−1/B). The bounded-exception factor (log log X)^K from the finite factor-stabilizer argument can depend on the divisors. Choose B so 1/B<ε. The positive gap in logarithmic exponents absorbs this factor and proves the stated estimate.

For a finite example, d=47·107=5029 has both local unit orders twice primes, 46 and 106. Its minimum admissible index is at least 23 and its sieve gain at least 22/23. The pair 167·227 yields 82/83. The pair 20327·20507 gives gain at least 10162/10163. These pairs only illustrate the construction: the proof of arbitrary B uses Dirichlet, without any infinitude claim about safe primes.

## All normalized divisors of the registered base

There are exactly seventeen d≡4 modulo 5 dividing 278460. For these the input class is already p=1 modulo d and the forbidden residue is −1. At d=9 and d=14, the unit groups are cyclic of order six and −5 is a square. The stabilizer cannot contain −1, excluding subgroups of even order. Its order cannot be three either, since that quotient would have exponent two. Therefore the stabilizer is trivial. At d=34 the unit group is cyclic of order sixteen, with unique involution −1, so again the stabilizer is trivial. For all three conductors the residue y=5⁻¹ is different from one. The complement map on divisors sends a residue t to y/t, which shows that A omits both −1 and −y. Starting with one element, each nonidentity factor strictly enlarges A, so at most |G|−3 nonidentity prime factors, counted with multiplicity, are permitted. This gives 3, 3 and 13 at d=9,14,34 respectively. The corresponding maxima are attained within the abstract residue model.

For the other fourteen conductors the elementary index-two lower bound suffices. Combining all seventeen gives

    count = O( X (1+log log X)^19 / (log X)^(509/48) ).

When all fourteen other indices are two they contribute zero exceptional factors. If one is higher, the gain of at least 1/6 in the logarithmic exponent absorbs every extra factor of log log X. The three special conductors alone contribute the displayed exponent 19 to the loglog term.

The original pinned release Lean 4.33.1 accepted all four decisions of `NestedReverse34.lean`. The word-for-word kernel reports are in `verification/reverse34-native/`. The first theorem uses only propext; the other three have no axioms. The independent finite search `engineered-divisors.py` enumerates the seventeen divisors, all normalized admissible growth states for 9,14,34, and the local prime and square-root data in `engineered-divisors.json`. The general sieve proof in this note is written mathematics.
