# One arbitrary word after a solid initial interval

**Theorem.** Let R≥2²⁴ and T=[R,3R−1]∪X, where X is any subset of the R positions [3R,4R−1]. If R≡1 or −1 mod 12, no finite ordinary S can have W₁(S)=W₃(T). For every residue of R the same conclusion holds if at least one of the eight octiles of the final word is empty:

    for some h∈{0,…,7}, X contains no 3R+i with hR/8≤i<(h+1)R/8.

The other seven octiles are arbitrary and may have arbitrarily many isolated marks or runs. A gap of at least a quarter-word containing a full octile also suffices. In the unrestricted phases this excludes all 2^R masks, including all odd |X| cases in the registered adjacent-support problem. There is no upper bound on ordinary height or cardinality.

This is a mathematical result in the OEIS A359795 adjacent-moment line initiated by the registered reduction attributed to @kamijyojapan. It uses the true cubic displacement formula and certified baseline words of [WideIntervalEdits.md](WideIntervalEdits.md), and is strictly stronger on these supports than a bound allowing only a small number of arbitrary toggles. It does not solve the unrestricted registered issue or report a new signed verdict.

## Reducing all masks to a finite carry machine

Put M=2^R and let x=Σ_{3R+i∈X}2^i. For the solid baseline T₀=[R,4R], the corresponding normalized high mask is 2M−1. Let Y₀ be its three forced output words [3R,6R) normalized at 3R. The preceding paper proves that the new high mask, modulo M³, is B+Cx with

    C=3+6M−12M²,      B=Y₀−C(2M−1)=Y₀+3−24M² (mod M³).

The ordinary prefix below 3R stays fixed. Write A_low for its exponent sum. The same exact period-60 baseline table gives
4(A_low−Σ[R,3R−1])+5R²+40R≥0.
The minimum coefficients across all 60 phases in the binomial basis starting at the first s≥75 in each phase are (3340,2640,0), using the exact affine counts and quadratic areas already proved there. Thus the low part costs at most 5R²/4+10R relative to its fixed exceptional counterpart.

Let B_{k,i} be the digits of B in the three words k=0,1,2, and y_{k,i} the corresponding digits of B+Cx. Process each i across all three words at once with multipliers m=(3,6,−12):

    t_k=B_{k,i}+m_k x_i+c_k,   y_{k,i}=t_k mod 2,   next c_k=floor(t_k/2).

A genuine input uses the carry at the end of the first word as the initial carry for the second, and similarly for the third; top overflow is discarded. All true states belong to
(c₀,c₁,c₂)∈[0,3]×[0,6]×[−12,7]. The stated ranges are stable under the recurrence and include the word-boundary carries. We allow any state in this box at each block start and any final state. This makes every computed minimum a lower bound for every actual mask. Adding 3 in the first baseline word and subtracting 24 in its third affect at most the first 4 or 8 bits, with no cross-word carry or borrow. This is checked on the first 16 bits of all 60 verified phases. Their periodic digits apply past position 480.

## Exact bounds independent of R

Divide relative positions into eight bins hR/8≤i<(h+1)R/8. For each input bit and three output bits the physical ordinary area minus the exceptional tail area is at least R/8 times the integral cost

    (24+h)y₀+(32+h)y₁+(40+h)y₂−(25+h)x.

This uses the lower endpoint of the bin on the positive bits and its upper endpoint on the subtracted bit. The coefficient streams repeat with period dividing 60. Use blocks of L=480 consecutive positions starting at a multiple of 480, entirely inside their bin; discard the first global block if it would otherwise be used. Each retained block starts after the transients and has exactly the same coefficient streams as the canonical phase-aligned block.

For each phase r, bin h, and choice “x free” or “x always zero”, start the 560-state table at cost zero on every state in the stated box. For 480 steps choose x=0,1 in the free case or x=0 in the zero case; propagate the three carries and keep the smallest cost reaching each new state. The smallest final cost is K_h. This enumerates all binary choices exactly by dynamic programming. The verifier uses integer costs and stores every one of the 960 block minima. The smallest is 1710.

There are at least R/(8L)−3 retained blocks in each bin: at most two partial endpoint blocks are lost and at most the single initial block is omitted. Across all bins at most 24L positions remain outside full blocks. Each omitted position contributes at least −4R. Consequently the high ordinary area minus the exceptional X area is at least

    [ΣK_h/(64 L)]R² − (3/8)(ΣK_h)R − 96LR.

In an empty-octile hypothesis use the zero table in that one bin and the free table elsewhere. After subtracting the 5R²/4 low-area term, the excess numerators ΣK_h−38400, in units 1/30720, have the following minima across all 60 phases:

| Empty octile h | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Excess numerator | 149 | 975 | 1801 | 2627 | 3453 | 4279 | 5105 | 5931 |

The largest total K sum in these cases is 71181. When r≡1 or −1 mod12, using all eight free tables gives excess 6060 or 1028, respectively, and maximum K sum 44460. Therefore a common lower bound for the total forced area minus the total exceptional area is

    (149/30720)R² − 72783R,

since (3/8)·71181+96·480+10<72783. For R≥2²⁴, log₂((n+2)!)≤4Rlog₂(4R)≤R²/4096 (n=|T|≤3R), by the elementary dyadic interval bound. Finally 2²⁴(149/30720−1/4096)>72783. Thus even without using the ordinary factorial, the forced-prefix power of two exceeds W₃(T)<(n+2)! 2^(ΣT). This proves the theorem.

The finite calculation is a certificate for infinitely many R and masks. The executable independently checks the signed carry convention on 124 input/carry cases and joins the three words directly for every one of the 8188 masks at widths 2 through 12. Those checks calibrate the arithmetic; the period and block lower bounds are what prove the unrestricted-height assertion. Some other residues do not pass the all-eight-free lower bound. No claim is made for them in the absence of an empty octile.


## How many masks remain on the other residue classes?

There is a uniform bound without the empty-octile condition. For every R≥8192, at most 38·Σ_(i≤⌊R/3⌋) binom(R,i) of all 2^R masks X can be compatible with equality. In particular the exceptional fraction is at most 38(3/2^(5/3))^R, which tends exponentially to zero.

Indeed, suppose each of the three output words has ≥R/3 ones and x has ≤2R/3 ones. The three output words contribute ≥(3+4+5)R²/3 to their exponent sum, and the input word contributes at most 4R·2R/3. After the fixed low-area deficit the surplus is ≥R²/12−10R, which exceeds log₂((n+2)!)≤R²/64 at the asserted R. A collision must therefore have either excess input population or one output word with too few ones. For a prescribed word value, the first output map has one preimage since 3 is odd. For the second map the coefficient is 6 and the initial carry has at most four values (0,…,3), giving at most 8 preimages modulo M. For the third the coefficient is −12 and its initial carry has at most seven values (0,…,6), giving at most 28 preimages. A union bound and binomial symmetry give the factor 1+1+8+28=38. Finally Σ_(i≤R/3) binom(R,i)≤2^(R/3)(1+1/2)^R=(3/2^(2/3))^R. No independence between the three output words is needed.
