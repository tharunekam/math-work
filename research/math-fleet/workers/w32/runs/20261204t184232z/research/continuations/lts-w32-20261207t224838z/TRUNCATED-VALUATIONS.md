# Exact truncated split-prime valuations and gcd-rich masks (research only)

Write w=v+iu primitive with opposite parity. For a rational prime p split in Z[i] as pi*bar(pi), assume pi^e exactly divides w, e>=1. Then bar(pi) does not divide w. Let Z=bar(w)a-wb denote the actual mixed difference. Modulo pi^e the second term vanishes, and bar(w) is a unit, so min(e,v_pi(Z))=min(e,v_pi(a)); modulo bar(pi)^e the first term vanishes, giving min(e,v_bar(pi)(Z))=min(e,v_bar(pi)(b)). The valuation of N(Z) at p is v_pi(Z)+v_bar(pi)(Z). Hence

    min(e,v_p(N(Z))) = min(e,v_pi(a)+v_bar(pi)(b)).

This exact equality uses capped valuations only. For e=1, p divides an actual distance norm iff pi divides a OR bar(pi) divides b. In particular the p-divisibility graph is the union of entire rows and columns; the prime divides every cross-distance iff at least one color is entirely covered. For a primitive complete norm palette neither color can be entirely covered at any p dividing N(w). For higher e there is an exact truncated additive syndrome, not a sufficient distance-equality criterion.

## Actual gcd-rich masks

Partition all split primes of each of several separated dyadic intervals into k groups by cyclic index, use their Gaussian factors to form d_1,...,d_k and w=product d_i. For each group i choose r small Gaussian integer points x_j,y_j, take A_i=d_i*x_j and B_i=conj(d_i)*y_j, then rotate/scale all A by conj(w), B by w. Templates have norm less than every selected p. For each group prime p, the exact valuation-one rule is p|N(Z) iff the A group or B group equals i. Every mixed pair thus has a divisor from each block, while each prime misses some mixed pair. For matching groups p^2 divides the norm. All statements are verified on actual complete palettes; no assumption that necessary residue labels suffice. Physical height divided by P=N(w) is tiny in these examples. The common integer gcd is computed directly and is not forced to be one by the selected-prime exclusions alone.

The gcd-rich examples specifically avoid the coprime-pin shortcut of the preceding theorem, though large leftover divisors may still force injective pins. The template choices and finite block scopes are experimental. No asymptotic gain or unrestricted optimality is claimed.

## Independent computational review

independent-review.js uses brute Gaussian divisors for small pins, direct integer coordinates, sorted labels, and bit-mask rather than recursive enumeration. It rereads the primary JSON and reproduces all finite pin and complete-palette counts. For the large CRT masks it uses a separate prime sieve, checks direct coordinate norms and the assigned divisor schedule without reconstructing CRT or modular square roots, and recomputes all relative height bounds. This is a same-worker independently written implementation, not external human review. The Gaussian coset proof was rechecked: coprimality follows from Bezout on u,v and parity; the circle bound follows by fixing an integer coordinate in the transformed lattice. The strict injection case is exact. Lean interfaces remain uncompiled.
