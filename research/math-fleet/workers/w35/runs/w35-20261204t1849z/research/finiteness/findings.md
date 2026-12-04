# Fixed odd powerful part: primary-source check

## Conclusion for the claimed H1

I found no established primary-source theorem giving finiteness, or a uniform bound on the two-adic exponent, for unitary perfect numbers whose only repeated odd prime-power component is exactly `5^4`. The verified historical results below do not supply that bound. This is a literature-search conclusion, not a proof that no such theorem exists anywhere.

The safe route remains the canonical balance equation and independently certified divisor/successor contradictions. The arXiv paper below does not justify replacing those steps by a universal Higgs-prime condition.

## Verified historical results and their scope

1. **M. V. Subbarao and L. J. Warren, “Unitary Perfect Numbers,” Canadian Mathematical Bulletin 9 (1966), 147–153, Theorems 3 and 4, pp. 152–153.** Theorem 3 gives finiteness when the exact power of two dividing the number is fixed. Theorem 4 gives finiteness when the number of distinct prime divisors is fixed. Neither hypothesis is fixed by our leaf. A finite set for each value of the exponent does not imply a uniform bound on that exponent.

   Primary source: https://www.cambridge.org/core/services/aop-cambridge-core/content/view/741FD190AF22FFAC67645BCB29324531/S000843950005267Xa.pdf/div-class-title-unitary-perfect-numbers-div.pdf

   DOI: https://doi.org/10.4153/CMB-1966-018-4

2. **S. W. Graham, “Unitary Perfect Numbers with Squarefree Odd Part,” Fibonacci Quarterly 27 (1989), 317–322, theorem on p. 317.** If the odd part is squarefree, the only unitary perfect numbers are 6, 60, 87360. The paper uses propagation through factors of `p+1`, uniqueness of odd successor divisors, and bounds on increasing chains from Mersenne primes. Its hypothesis excludes `5^4`, so this theorem cannot be instantiated at our target.

   Primary source: https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf

   DOI: https://doi.org/10.1080/00150517.1989.12429544

## Why a fixed-powerful-part theorem requires care

This is a direct mathematical scope check. Our conditions imply

`n = 2^a * 5^4 * s`, where `s` is odd, squarefree, and coprime to 10.

Since the leaf assumes `a >= 128`, the **full** powerful part includes `2^a`: it is `2^a * 5^4`, not just `5^4`. A theorem for a fixed full powerful part would therefore fix `a` as well, and would not solve the requested uniform bound with varying `a`.

Writing `sigma(s)` for the ordinary divisor sum, which equals the unitary divisor sum because `s` is squarefree, the exact equation is

`(2^a + 1) * 626 * sigma(s) = 2^(a+1) * 625 * s`.

Equivalently,

`sigma(s)/s = (625/313) * 2^a/(2^a+1)`.

The rational value varies with `a`. Finiteness at each fixed value does not supply the uniform estimate needed by H1. Nor does fixed odd powerful part itself fix the number of squarefree odd prime factors.

## Current arXiv paper: limitations and invalid intermediate steps

**Tom Maciejewski, arXiv:2605.20475v2, 24 May 2026**, is titled “Bounded-box reductions in the Subbarao–Warren problem for unitary perfect numbers.” Its abstract presents bounded computations and a thinness result, not a finiteness proof. The auxiliary `H_even` finiteness assertion is Conjecture 7; the final finiteness theorem is conditional on additional analytic hypotheses.

Primary source: https://arxiv.org/html/2605.20475v2

Proposition 1 (§1.1) does not establish its claimed universal 3-Higgs implication. It uses a divisibility chain through `p-1` and an exponent cap not supplied by the unitary-perfect balance. Those intermediate assertions fail arithmetically:

- Always `p^e+1 = 2 (mod p-1)`. In particular, 6 does not divide `7^1+1=8`. This is a component of the actual unitary perfect number 87360. Propagation from `p^e+1` does not establish propagation from `p-1`.
- The asserted inequality `v2(q^e+1) <= e` fails for `q=3,e=1`, since `v2(4)=2`. This is already a component of 6.
- A universal component cap `e <= 3` is incompatible with the `5^4` component in the fifth known example and our target.

These observations refute the displayed intermediate arguments, not necessarily the ultimate universal proposition. The proposition would need an independent valid proof before use in Lean. Factor-cache entries may still be useful numerical leads after independent arithmetic checks.

## Research status

This investigation made no Lean proof-file changes. The parent already downloaded the paper’s factor cache and frontier, so those were not downloaded again here. Local HTML snapshots and extracted text are research notes only. The six actual mathematical helpers still require their hosted compiler and axiom-audit result.
