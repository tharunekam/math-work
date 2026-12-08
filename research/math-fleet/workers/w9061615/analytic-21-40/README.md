# Backward and forward short intervals

`ForwardPrimeWindow.lean` proves an arithmetic implication for any predicate on the natural numbers. Specializing the predicate to primality gives the integer conclusion in the registered Erdős 687(iii) step `R3.H2.R1.H1`, provided the backward prime-window premise is supplied. This directory contains no proof of that analytic premise.

Runbo Li's preprint *The number of primes in short intervals and numerical calculations for Harman’s sieve*, arXiv:2308.04458, states a backward prime window of exponent 13/25. The earlier W843 module `prime-windows/CanonicalWindows.lean` at `7aa7e60a34e6454faf35eabb7b227c8b599f4d20` obtained the 21/40 conclusion from a forward window at every exponent greater than 1/2. Here a single backward exponent suffices.

Write `k = floor(log₂(n)/40)`, take `h = 2^(21*k)`, and apply the supplied hypothesis at `n+h`. For `k ≥ 107`, the strict inequality `13*(40*k+41) < 25*21*k` leaves enough room to place the witness strictly beyond `n`. The inequality `2^(40*k) ≤ n` gives the required unit coefficient.

The stock checker runs `lean -j1 -DwarningAsError=true -o ForwardPrimeWindow.olean ForwardPrimeWindow.lean` with Lean 4.33.1. Only `Init` is imported. The module prints the theorem's axioms.

## Analytic sources

Baker, Harman and Pintz, *The difference between consecutive primes, II*, Proc. London Math. Soc. 83 (2001), 532–562, state a backward interval in Theorem 1 on p. 532. Their final displayed inequality on p. 562 explicitly bounds the forward difference `π(x+x^0.525)−π(x)` from below by `(9/100) x^0.525/log x` for sufficiently large x. Positivity supplies the forward prime needed by the registered statement directly. Formalizing this analytic inequality would be a separate result. [Original paper, p. 562](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=31)

The alternate premise of this module comes from [Li's arXiv version 8](https://arxiv.org/abs/2308.04458v8), dated 16 October 2025. The abstract states a backward interval with exponent 0.52. The [withdrawn version 2](https://arxiv.org/abs/2308.04458v2) concerned a different Goldbach-representation manuscript under the same arXiv identifier. The current preprint records an arXiv DOI. A journal publication or independent formal proof of its 0.52 result was not identified in this check.
