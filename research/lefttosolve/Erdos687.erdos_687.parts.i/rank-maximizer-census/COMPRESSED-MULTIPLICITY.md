# Counting maximizing squarefree moduli from the 102 physical congruence systems

For the fourteen classified ranks, the number of squarefree moduli realizing a maximum gap at a given positive integer has an exact formula with 108 terms across all ranks. The 102 positive terms use the ordinary number of distinct prime factors, denoted by $\omega$. Six subtraction terms account for a modulus completing two congruence systems at the same start. At rank 24 the formula has the particularly simple form
$$
N_{24}(a)=\mathbf1_{\{a\ \mathrm{is\ a\ rank\text{-}24\ start}\}}\,
\omega(a+116)\,\omega(a+120).
$$
On the two admissible classes, these two shifted integers are odd and differ by four. Thus their prime divisors are disjoint, and every choice of one from each gives a different modulus.

## Formula

Use the original ordering of the congruence systems in [physical-starts.json](physical-starts.json), indexed starting with zero within each rank. Each such system fixes a set of primes and the residues of the left endpoint $a$ at those primes. For a nonempty collection $J$ of systems at one rank $k$, combine their prescribed congruences. Conflicting prescriptions contribute zero. Write $F_J$ for the union of the fixed primes and $T_J$ for the interior offsets missed by every prime in $F_J$ under the combined prescriptions. Write $I_J(a)$ for the indicator that $a$ satisfies the prescriptions. Then
$$
N_k(a)=\sum_{\substack{J\ne\varnothing\,\mathrm{compatible}\\ |F_J|+|T_J|=k}}
(-1)^{|J|+1} I_J(a)\prod_{t\in T_J}\omega(a+t).
$$

Every singleton $J$ contributes. The only larger contributing collections are the six pairs in the table.

| Rank | Cylinder indices | Offsets in the subtraction term |
| ---: | --- | --- |
| 27 | 2 and 3 | 180, 204 |
| 27 | 7 and 8 | 80, 104 |
| 39 | 3 and 5 | Empty |
| 39 | 4 and 6 | Empty |
| 39 | 28 and 30 | Empty |
| 39 | 29 and 31 | Empty |

At rank 39 each subtraction is exactly the indicator of its two systems. At rank 27 it is an indicator times the product of the two displayed prime-factor counts.

## Why the count is exact

For a fixed positive start $a$ and compatible system $C$, consider all squarefree rank-$k$ moduli realizing the gap and containing the primes fixed by $C$. The holes of $C$ are pairwise coprime after translation by $a$. Indeed, every prime divisor of a difference of two hole offsets lies among the fixed primes, and all the holes avoid the fixed prime classes. This property follows from strict increase of the global maximum with rank and is also verified for each system in [the physical classification](PHYSICAL-STARTS.md). An extra prime therefore covers at most one hole. Every realizing modulus contains the fixed primes of at least one of the reduced systems, since its full normalized state extends a retained system.

For an intersection of these families, the modulus must contain $F_J$. The offsets that remain are a subset of the holes of any member of $J$. They still give pairwise coprime integers greater than one, all coprime to $F_J$. If $|F_J|+|T_J|>k$, the rows left to choose cannot cover them all. The reverse strict inequality is impossible at a compatible start. One prime divisor per missed integer would then cover an extremal interior with fewer than $k$ primes. At equality, every choice of one prime divisor per hole gives a different squarefree modulus of the required rank. Both endpoints are units because an additional covered endpoint would contradict global maximality. Inclusion–exclusion over the families gives the formula.

## Reproduction

Run `node compressed_multiplicity.mjs` in this directory. The verifier checks all jointly compatible system collections and expands each unrestricted factor as its count of prime divisors at least the half-width plus individual congruence indicators for smaller primes. Each new small prime fixes the start residue uniquely. The signed coefficients of the normalized states are all one after cancellation. At each of the fourteen ranks their complete sorted lists have exactly the archived SHA-256 of the separate balanced-row enumeration. The comparison covers all 12,186 normalized states and retains their multiplicities.

## All moduli at the first physical starts

Exactly one of the 102 congruence systems is active at the first positive start of each of the fourteen ranks. The number of distinct maximizing squarefree moduli at these starts is therefore a single product of ordinary prime-factor counts in each case.

| Rank | 24 | 27 | 30 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Realizing squarefree moduli | 9 | 27 | 36 | 6 | 3 | 1 | 1 | 1 | 1 | 2 | 8 | 1 | 1 | 1 |

At rank 24 the three prime divisors of the first shifted hole are 499, 10,222,585,993,847 and 579,942,410,265,731. The second hole has prime divisors 647, 492,178,331 and 9,290,079,221,958,048,671. Choosing one from each list gives all nine moduli after multiplication by the fixed prime product.

[The complete factorizations](first-multiplicities.json) specify every choice at every rank. Run `node first_multiplicities.mjs` to reconstruct the 98 distinct squarefree moduli and check the gcd at both endpoints and every interior integer. This also checks that every factorization multiplies to its prescribed shifted physical start. The primality check uses trial division for small factors and the recursive Pocklington criterion from [the existing witness certificates](MULTIPLICITIES.md) for larger factors. The new file supplies 68 additional Pocklington certificates. Across new and existing certificates the verifier established primality of 192 distinct integers. Each earlier first-witness radical appears in the enumeration.

[Leading and second-order mean multiplicity coefficients](MEAN-MULTIPLICITY.md)
