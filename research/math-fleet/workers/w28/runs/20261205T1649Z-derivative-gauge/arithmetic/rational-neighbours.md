# Closest finite prime patterns at three rational centres

The exact search takes the infimum separately on each side over all squarefree supports with at most the given number of distinct primes. For 3/4 and 5/8 it covers every support. For 1/2 it covers odd supports, since 2 alone attains that rational. The table gives the unique final support on either side by appending the indicated prime to the displayed prefix. The archived JSON gives the exact distances, including every earlier search rank.

| Centre | Maximum number of primes | Common prefix | Last prime below | Last prime above |
| --- | ---: | --- | ---: | ---: |
| 1/2 | 7 | 3, 5, 17, 257, 65537, 4294967311 | 1229782942255939559 | 1229782942255939601 |
| 3/4 | 6 | 5, 17, 257, 65537, 4294967311 | 1229782942255939559 | 1229782942255939601 |
| 5/8 | 6 | 3, 17, 257, 65537, 4294967311 | 1229782942255939559 | 1229782942255939601 |

For 3/4 the gaps are exactly 75/6049464340254702405050803312014655588 below and 3/355850843544394271273784565353676796 above. The denominators of the two interior centres are not squarefree, so no Euler product on a squarefree support equals either rational. Every even support has ratio at most 1/2, far outside the two search windows around 3/4 and 5/8.

## Exhaustion

Use the greedy approach from above to find one actual prime support on each side, and let B=u/v be the larger of their distances. The candidate supplies a window, without assuming extremality. Every smaller rank lies outside this window by the preceding exact row, or initially by the rational separation theorem. At a visited prefix A/d>x=a/b, E=bA−ad is a positive integer. Adding t increasing primes, all at least p, reduces the current ratio by at most tA/(dp). A future hit therefore requires

    p ≤ floor(t b A v/(Ev−bdu)).

The denominator is positive because the current prefix is outside the candidate window. A prefix already below x only decreases. At the last step, the necessary and sufficient interval for p comes directly from |Ep−bA|v≤bdpu. An exact integer ceiling and floor include both endpoints.

When exactly two primes remain, an improving penultimate prefix must be above x since every lower-rank hit was excluded. Let C be the preceding bound on p. A candidate final prime q then has q≤bA(p−1)v/[(Ep−bA)v−bdpu]. The nonzero final numerator gives q≥v/(bdpu). Combining these estimates supplies the additional bound

    (Ep−bA)v ≤ bdu C + b²dAu C(C−1).

This cuts the multi-billion prime range to a short interval with exactly the same possible winners. Every state and bound in the code uses integer arithmetic. Primality is determined by trial division at tiny inputs and by strong Miller–Rabin tests to the first twelve prime bases below 2⁶⁴. The program aborts outside that certified range. [Sorenson and Webster, *Strong pseudoprimes to twelve prime bases*](https://doi.org/10.1090/mcom/3134)

The rank-seven search at 1/2 visited 53,386 rank-five prefixes and 1,081 penultimate prefixes. Independent BigInt implementation gave identical winners, gaps, prefix counts, and two hits in the closed candidate window. These finite certificates place exact lower cutoffs on the number of prime factors in a near hit; they leave larger supports open.

Run `node rational-neighbours.mjs 3 4 6` for the first nonattained centre, or substitute `5 8 6` or `1 2 7`. The JSON contains exact integers encoded as decimal strings.
