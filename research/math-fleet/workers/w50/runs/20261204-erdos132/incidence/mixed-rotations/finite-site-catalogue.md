# A complete finite coordinate list for a fixed rotation group

Let m be even and S be the explicit finite set from bounded-prime-support.md, taking all finite prime ideals above the specified rational primes and all infinite places. Define T={u in O_(K,S)^× : 1−u in O_(K,S)^×}, for K=Q(ζ_m). The preceding result proves that, in a noncollinear one-rare set normalized at a diameter [0,1], every nonreal site belongs to

    Z = {(1−b)/(1−c) : b∈T, c∈μ_m, c≠1}.

The same single solution set T suffices for the real sites. In particular no additional S-unit solver is needed after choosing the nonreal anchor. The whole finite catalogue of potential one-rare sets, up to similarity, is effectively computable for each m and tests need not introduce a single unknown real coordinate.

## The discriminant of a nonreal site

For an actual nonreal w put a=w/conj(w), b=(1−w)/(1−conj(w)), c=b/a. Each is an S-unit, c is torsion, c≠1, and 1−c is an S-unit. We proved 1−b is an S-unit; identically 1−a is an S-unit: since |1−w| is nonzero, 1−w=(b−c)/(1−c)=c(a−1)/(1−c), and 1/(1−w) is integral. Thus w, conj(w), and w−conj(w)=conj(w)(a−1) are all S-units. One can enforce these necessary tests on the candidate list Z.

## Recovering real coordinates

For a real nonzero site x distinct from 1, set λ=(x−w)/(x−conj(w)). This is the doubled direction of a segment and is an S-unit. It differs from 1 because w is nonreal. Solve to obtain x=(w−λ conj(w))/(1−λ). Set γ=λ conj(w)/w. Then γ is an S-unit, and so is 1−γ. Indeed fix Q outside S. If 1−γ vanished modulo Q, then λ≡w/conj(w)≠1 modulo Q since w−conj(w) is a unit there. The numerator 1−λ of 1/x would be a Q-unit and its denominator w−λconj(w) would have positive valuation, violating integrality. The denominator cannot be zero since x≠0. Since γ itself is a Q-unit, no negative valuation is possible for 1−γ either. This proves γ∈T.

For each w in the finite nonreal list and γ∈T, take λ=γ w/conj(w) and, when λ≠1, form x=(w−λconj(w))/(1−λ). Retain real x between 0 and 1 with the required integral reciprocals at both anchors. Every real site of any actual counterexample occurs in this finite union. The anchor test does not assume that a real site's own denominator has support only in S.

## Finite decision for each conductor

Select a nonreal w, append the real candidates from its formula, the anchors and the finite list of other nonreal candidates. Graph edges can be pruned by integrality of reciprocal differences and the upper bound on every conjugate distance. Enumerate the remaining subsets containing the anchors and w, compute exact squared-distance multiplicities, and test the rotation group for each surviving subset. This is a mathematical termination statement for any *fixed* conductor; a full run for all conductors is not claimed. Correctness uses a complete S-unit equation solution set and exact arithmetic in the given number field. The geometric proof of the finite coordinate lists uses only the diameter normalization, actual equal-distance rotations and the three-step graph argument.

Effective S-unit computation is established in Alvarado, Koutsianas, Malmskog, Rasmussen, Roe, Vincent and West, “A robust implementation for solving the S-unit equation and several applications”, https://arxiv.org/abs/1903.00977.
