# Equality barriers and sharpness for row-preserving extension

Suppose \(P\) contains \(m\ge1\) fresh primes and \(m+1\le x\). Put \(k=m+1\), \(h=H(k)\), \(B=h+1\), and \(N=Y(x)\). The finite transfer gives \(Y(z)\ge N+h\).

## What equality forces on an actual optimizer

If \(Y(z)=N+h\), choose any old maximizing assignment on \([1,N]\). In either immediately adjacent strip of \(B\) positions there must be at least \(k\) old survivors. With at most \(m\), assigning distinct new primes would cover the strip. After removing either end of a strip of \(B\), its \(h\) positions contain at most \(m\) old survivors by the admissible diameter bound. Thus each strip contains exactly \(k\) survivors, including both endpoints. Their offsets form two diameter-minimizing admissible \(k\)-tuples.

In coordinates where \(L,R\subseteq[0,h]\) are the normalized left and right patterns, the actual blockers are \(L-h\) and \(R+N+1\). Both include their strip endpoints. Taking \(t\) positions on the left and \(B-t\) on the right must leave at least \(k\) blockers for every \(0\le t\le B\); otherwise the new primes cover them all. In particular the suffix count of \(L\) is at least the corresponding suffix count of \(R\) at every cut. For any cut attaining exactly \(k\) blockers, no two can coincide modulo any new prime. If they did, that prime would cover the pair and the other \(m-1\) would cover the remaining blockers. All blockers in both strips must simultaneously avoid an old class modulo every prime through \(x\).

For example \(k=2\) has the unique normalized pattern \(\{0,2\}\). Both strips could simultaneously survive the old class modulo 3 only if \(N+1\equiv1\pmod3\). Thus when \(x\ge3\), one new prime increases the odd maximal width by at least four whenever \(Y(x)\not\equiv0\pmod3\). For \(k=4\), the unique minimal pattern is \(\{0,2,6,8\}\); when \(x\ge7\), equality in the three-prime bound \(Y(z)\ge N+8\) requires the even \(N+1\) to be one of \(22,82,112,172,202\bmod210\). These restrictions are necessary. They do not assert existence of an attaining global assignment at those residues.

## Worst-case sharpness in both directions

The bound \(h\) is optimal for the different universal problem in which one must retain a *prescribed* old assignment whose covered interval is locally maximal. Fix \(k=m+1\ge2\), take an admissible \(k\)-tuple \(U\subseteq[1,B]\) of minimum diameter \(h\), and translate it to contain 1 and \(B\). Choose arbitrarily large positive \(N\) such that \(N+B\) is divisible by every prime through \(2k\). Prescribe two blocker sets,
\[
 U-B\ \subseteq[1-B,0],\qquad U+N\ \subseteq[N+1,N+B].
\]
For any prime \(p\le2k\) both copies have the same residues and leave a class unused. Larger primes have more classes than the total number of blockers. Their union therefore leaves a class available at every old prime.

Cover each integer \(1,\ldots,N\) using its own distinct old prime greater than \(N+2B\). None of these assignments touches a blocker because the prime exceeds the entire span. Take \(x\) at least as large as every selected prime, and at every other old prime choose some class missing the blocker union. The old interval is now covered and both of its immediate neighbors survive, so it is locally maximal. Every new prime exceeds the full span and can cover at most one blocker.

Any extension containing the old interval and adding \(B\) total positions takes a suffix of the left strip and the complementary prefix of the right strip. Exactly \(k=m+1\) blockers are then present. Thus \(m\) new primes cannot extend this prescribed assignment by \(B\), even allowing arbitrary use of both sides. Shorter old covers and the empty interval are not needed in this construction. The chosen old interval need not attain the global \(Y(x)\). The example therefore identifies a limit of arguments preserving arbitrary old local runs; it gives no upper bound for the new global \(Y(z)\).

Brunel's [short-interval argument](https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/couverture_par_echelles_687.tex#L1553-L1567) already proves the least admissible diameter is the sharp universal one-sided capacity in the indicated range. The construction here deals expressly with arbitrarily long, locally maximal old runs and arbitrary divisions of added positions between their two ends. No priority claim is made.
