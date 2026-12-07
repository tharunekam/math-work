# Two-row Hall obstructions for all integer periods near twice the cutoff

Consider intervals of H = 2n − s consecutive integer slots, with s → infinity and s = o(n). Let C(X) count unordered pairs of distinct periods d,e ≤ n whose sets of hits in (X,X+H] both consist of the same single integer. This counts exactly the two-row Hall obstructions for H ≥ n. The average over one full divisibility period is μ. Arbitrarily many row periods can share factors.

**The period mean.** With natural logarithms,
    
    μ = s³ log(s)/(4π² n²) · (1 + O(1/log(s) + s/n)).

In particular, if s ∼ t (n²/log n)^(1/3), t>0 fixed, then μ → t³/(6π²). If s is little-o of that scale, a uniformly chosen X has no two-row obstruction with probability tending to one (bounded s follows directly from the exact formula). The first moment is not a Poisson limit or a matching theorem for the whole family.

**Which pairs contribute.** Sample an offset and an obstructing pair with unit weight for each pair-occurrence over the full period. Then log gcd(d,e)/log s tends in distribution to the uniform law on [0,1]. For fixed 0 ≤ α ≤ 1, the limiting fraction of pair-occurrences with gcd(d,e) ≤ s^α is α.

**A sharp averaging length for arbitrary starting blocks.** Put W = sum_{d<e} max(2d−H,0) ∼ s³/24. For every M ≥ 1,
    
    max over A | (1/M) sum_{A≤X<A+M} C(X) − μ | ≤ W/M.

If s ≤ M = o(n²), the aligned start A = lcm(1,...,n) − n attains (1+o(1))W/M as a positive excess. Consequently uniform relative convergence of local means to the period mean holds when M/(n²/log s) → infinity. No asymptotically smaller order suffices. At M ∼ c n²/log s the worst relative discrepancy tends to ζ(2)/c. All these assertions concern the actual moduli 1 through n.

## Exact residues and their first moment

Write d<e. Every row has a hit when H≥n. The hit y measured in one-based coordinates is the unique hit for d precisely when d divides X+y, y≤d and y>H−d. The bounds for e then follow automatically. Thus y ranges through the integer block H−d<y≤d, with w_d=(2d−H)_+ elements. Write L=lcm(d,e). Each y contributes the single residue X ≡ −y (mod L). All these residues are distinct because w_d ≤ d ≤ L. This proves the exact identity
    
    μ = sum_{H/2<d<e≤n} (2d−H)/lcm(d,e)
      = sum_{H/2<d<e≤n} (2d−H) gcd(d,e)/(de).

Since both periods lie within s/2 of n, replacing de by n² produces relative error O(s/n), uniformly. The following weighted gcd calculation evaluates the numerator and identifies which divisors contribute.

For h=1,...,s set I_h={d≤n: 2d−H≥h}, of length T_h=floor((s−h)/2)+1. Then w_d is the number of levels h with d∈I_h. In any integer interval of length T, the number of unordered pairs with coprime entries is
    
    T²/(2ζ(2)) + O(T log(2T)).

Indeed expand 1_{gcd=1} by Möbius inversion, and count binomial(N_k,2) pairs of multiples of k. For distinct entries one may truncate at k≤T. Here N_k=T/k+O(1), and replacing binomial(N_k,2) by T²/(2k²) costs O(T/k+1) per k. The tail of the absolutely convergent inverse-square Möbius sum costs O(T). The constant is uniform in the starting point.

For gcd exactly g scale both entries by g. The scaled interval has length T/g+O(1). Multiplying the preceding estimate by g gives
    
    sum_{pairs in I, gcd=g} gcd = T²/(2ζ(2)g) + O(T log(2+T/g))   (1≤g≤T).

Summed over any initial range 1≤g≤min(G,T), the errors are O(T²), since sum_{g≤T} log(2+T/g)=O(T). The harmonic sum contributes log(min(G,T))+O(1) for 1≤G≤s. After summing over h, replacing this logarithm by log G has total error O(s³): use T_h≤s and sum_h T_h² log(s/T_h)=O(s³). Finally sum_h T_h²=s³/12+O(s²). Uniformly in real G∈[1,s], this proves
    
    sum_{d<e, gcd(d,e)≤G} w_d gcd(d,e)
       = s³ log G/(24ζ(2)) + O(s³).

Dividing by de as above proves both the mean and the occurrence-weighted gcd law. The constant uses ζ(2)=π²/6. The normalization for the critical scale also uses log s ∼ (2/3) log n.

## Short blocks of offsets

For each pair the allowed X form one cyclic interval of w_d residues modulo L. In an arbitrary M integer offsets the count differs from M w_d/L by at most w_d. Summing proves the stated upper bound. Summing the weights alone by the same level decomposition gives W=sum_h binomial(T_h,2)=s³/24+O(s²).

To see sharpness replace X by X−lcm(1,...,n) and use the offset interval [−n,−n+M). It contains every integer block of residues [−d,d−H) associated with the unshifted hit 0 when M≥s. Fix G growing slowly enough that G M/n²→0, with G≤sqrt(s). For gcd(d,e)≤G, the period L=de/g exceeds both M and s by a factor tending to infinity. Exactly the w_d offsets of the central block are counted, whereas M w_d/L=o(w_d), uniformly for these pairs.

The remaining weights carry o(W): for g>G the number of pairs divisible by g in an interval of length at most s is O((s/g+1)²), and the distinctness of the entries gives g≤s. Multiplying by at most s and summing gives O(s³/G+s² log s). This upper bound applies in particular to pairs whose actual gcd exceeds G. Each remaining pair has discrepancy at most its weight. Combining these estimates proves that the aligned excess is (1+o(1))W/M whenever s≤M=o(n²). Negative relative shifts can always be moved by a multiple of the common period into the domain of nonnegative X.

For M<s, at least a constant fraction of the offsets in a block chosen around X=−H/2 see every row d>n−s/4 as a singleton at the common divisible site: the common admissible region in X has length at least s/2−O(1). Thus some such block has local mean ≫s² whereas μ=o(s²). Together with the s≤M case this also rules out uniform relative convergence along any sequence failing M≫n²/log s in the sense of a diverging ratio. If M is comparable to that threshold, dividing the sharp bound W/M by μ gives the constant above.

## Reproduction

The companion JavaScript program checks the residue formula at 5,236 signed local windows against explicit row-by-row enumeration, and checks the exact period numerator in 133 finite instances totaling 496,320 actual offsets. It also reports the normalized mean and the attained discrepancy in six larger cases. The finite replay uses exact integers for interval and period counts. The asymptotic comparisons in its demonstration table use floating point. `node check_integer_singletons.js` reproduces integer-singletons-receipt.json.

The previously verified PrimeSingleton.lean contains the deterministic uniqueness and two-row threshold for general positive periods without a primality hypothesis. The gcd asymptotic and sharp local averaging result here are written mathematics, with the finite program as an independent check of the formulas.

Background on classical gcd and lcm sums: [On certain sums concerning the gcd's and lcm's of k positive integers](https://arxiv.org/abs/1805.10877). The shifted-interval error and the aligned discrepancy above are derived directly.
