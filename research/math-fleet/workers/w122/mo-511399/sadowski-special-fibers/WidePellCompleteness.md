# All positive inputs on the first 3,200 complementary coefficient triples

In the canonical order of the 16,032 remaining primitive triples, exactly 130 of the first 3,200 have three positive integral inputs. Each of the other 3,070 has exactly two. The input variable has no upper cutoff in this conclusion. The three cases below required an argument independent of Mordell–Weil generators.

| Coefficients | All positive inputs | Admissible squareclass triples | Pairs of Pell orbits |
| --- | --- | ---: | ---: |
| (2, 133877, 178503) | 1, 8 | 4 | 1,896 |
| (8, 14657, 58631) | 1, 7 | 8 | 216 |
| (9, 25033, 106663) | 5, 7 | 7 | 717 |

The elliptic logarithm certificates cover the other 3,197 cases. Their rank distribution and all 64 packet hashes appear in `wide-audit-3200.json`. The recorded finite searches counted 4,738,786 norm candidates, and six models required use of the full two-primary torsion to check independence. The missing fourth generator on the three displayed curves has no role in the following argument.

## Two Pell equations with a common input

Write each factor as 1+ax=d₁y₁² and likewise for b,c. The monic curve with X=abc x has signed squareclass coordinates given by X+ab and X+ac. The bad primes divide the differences of −ab, −ac and −bc. The real signs, multiplication of local squareclasses, the full local images at 2 and odd bad primes, and necessary integral congruences give the finite list in each record. If a sampled odd local image has fewer than four elements the implementation discards that condition. This can only enlarge the candidate set.

For each pair of coefficients a<b the corresponding norm equation has h=2ab, g=a+b, k=b−a and U=hx+g. Then U²−DV²=k² for squarefree D equal to the squarefree part of ab times the omitted factor's squareclass. Every positive solution lies on an orbit α=γ εᵐ, with α=U+V√D, for an integer unit ε>1 of norm one. Reducing by integral powers of ε puts γ in [k/√ε,k√ε]. In this interval the rational part of γ is at most k√((E+1)/2) where E is the rational part of ε. Both signs of the radical are included. Each enumeration checks this exact integer bound and k² as the norm.

Take a second pair with data h′,g′,k′, β=δ ηⁿ. Put τ=log ε/log η and μ=log(h′γ/(hδ))/log η. The Hajdu–Herendi bound on the short integral chart supplies log X<10²⁰⁰ independently of rank. The entire bound is checked with integer inequalities in `wide_gap.py`, using the same short model and Theorem 1 as `AllHeightCensus.md`. Since α≤2(hx+g), γ≥k/√ε and log ε>1, we obtain 0≤m<10²⁰¹. Nonnegativity follows from α>k and γ≤k√ε. The corresponding bound holds for n.

The identities α+k²/α=2(hx+g) and β+k′²/β=2(h′x+g′) give |h′α/(hβ)−1|≤4/x for x≥1, since g/h,g′/h′≤1 and k/h,k′/h′<1. For x≥8 this yields |mτ−n+μ|≤8/x. For each orbit pair the programs enclose τ and μ, then find integers p,q,k₀ with q≤10²⁸⁰ and ‖qμ‖−10²⁰¹|qτ−p|>1/1000, where k₀ attains the distance to the nearest integer. Multiplying the linear form by q therefore gives |mτ−n+μ|>1/(1000q). Combining the bounds gives x<10²⁸⁵. Two generalized Pell implementations then exhaust every input through 10²⁸⁵ and check the original cubic ordinate.

The first calculation uses FLINT/Arb intervals. The second enumerates each reduced norm orbit independently and encloses its logarithms by integer square roots and the rational series for 2 artanh(z), with 0≤z≤1/3 after range reduction. The replay reproduced every orbit count, maximal denominator and digest of the 2,829 integer approximation triples.

To reproduce the global rows, run `python complete_wide_gap.py 1329 2765 2910` and `python wide_gap_replay.py 1329 2765 2910`. The remote packets are ordered by decreasing number of known inputs and then lexicographically by coefficient triple. To reconstruct the 3,197 elliptic certificates, run `python audit_wide.py 7c1ca66cfe3836cb211543fadde3e910d3da9009 3200 --full`. The recorded generator coordinates and all-height results are sufficient for that replay. The special completeness records include the local images, orbit counts, bounds, finite norm counts and exact ordinates.
