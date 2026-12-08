# How many residue classes can bridge the gap?

At cutoff N=p t², suppose at most m points of a Sidon prefix are exceptions and all remaining points lie in a collection of r residue classes modulo p. Each individual class has at most 2t points. After subtracting the common residue and dividing by p the quotient set is Sidon in [0,t²]. Its ordered pairs are recovered by the sum and their order. The entire prefix therefore has at most m+2rt points.

If 1≤r≤m choose t=⌊m/r⌋. Then rt≤m≤2rt and the prefix has at most 3m points. A uniform quartic bound N≤C A(N)⁴ at this specific cutoff implies p t²≤81Cm⁴≤324 C r²m²t², hence p≤324 C r²m². Thus if p/m² diverges and C stays fixed, the bridge needs a number of residue classes growing at least on the order of √p/m. This applies even if the residues, the exceptional points and the bridge are chosen anew at every stage.

The direct finite check considers every Sidon subset of [0,18], every nonempty subset of residues for each modulus up to 9, and all feasible exceptional budgets up to 6. It tested 3,894,926 admissible configurations. The Lean module also keeps the sharper constant 81 for an individual residue at the unoptimized cutoff pm².
