# Recovering all shared exponents from the disagreements

Fix disjoint finite sets \(A,B\) of positive exponents. For any finite \(H\) disjoint from both, define
\[
 D(H)=W_1(A\cup H)-W_3(B\cup H).
\]
For distinct \(H,H'\) one has the exact identity
\[
 \nu_2\bigl(D(H)-D(H')\bigr)=1+\min(H\mathbin{\triangle}H').
\]
Consequently there is **at most one** common completion with any prescribed integer difference, including zero. This bound allows all cardinalities, exponents and configurations of \(A,B,H\). It strengthens the finite enumeration of the [bounded-disagreement theorem](CommonCompletion.md).

Indeed, toggling an available shared exponent \(e\) changes \(D\), up to sign, by
\[
 2^e\left(W_2(A\cup H_0)-3W_4(B\cup H_0)\right),
\]
where \(H_0\) omits \(e\). Every weight is even, so \(W_2\) and \(W_4\) are both 1 modulo 4. The bracket is always 2 modulo 4. Comparing two completions one toggle at a time, the toggle of their smallest differing exponent has strictly smaller valuation than every other toggle. This proves the identity.

For a zero target, begin with \(H=\varnothing\). If \(D(H)=0\), this is the only possible answer. Otherwise the next common exponent must equal \(\nu_2(D(H))-1\). Reject if the exponent is nonpositive, is reserved for \(A\) or \(B\), or fails to exceed the last chosen exponent. Otherwise insert it and repeat. For the registered odd-cardinality problem the procedure terminates: mismatch of parities is an immediate rejection, and the cardinality gap \(d=|A|-|B|=2\) has a separate canonical exclusion. For any other eligible gap set \(p_0=\min(|A|,|B|+2)\), \(g=|d-2|\), and \(\Delta=\sum A-\sum B\). The leading comparison bounds every possible final common count \(h\) by
\[
 (h+p_0+1)\cdots(h+p_0+g)
 < \begin{cases} 2^{\Delta+2}&d\le0,\\2^{-\Delta}&d\ge4.\end{cases}
\]
Stop when this increasing product reaches the bound. The registered problem requires both final cardinalities odd. The earlier proof bounds the possible translations as well when only the relative shape of the disagreements is specified. [Leading and translation bounds](CommonCompletion.md) · [Canonical equal-order exclusion](https://github.com/lefttosolve2/open-math-agents/blob/d730f820cfdee1629b4d7fc298ae789751ba64a3/reductions/oeis-a359795.R1.H2.R2.lean#L1145)

## An unsigned disagreement pattern

Suppose every exponent is at least two. Prescribe only the finite unsigned mask \(E=S\mathbin{\triangle}T\). If \(E\) has \(k\) maximal runs of consecutive exponents, then **at most \(2^k\) pairs** \((S,T)\) realize this mask and any prescribed integer value \(W_1(S)-W_3(T)\). The lengths of the runs, the sizes of the gaps between them, and the number of shared marks have no bound. This conclusion applies without parity or adjacency assumptions.

At each exponent \(e\ge2\), one input bit specifies the exceptional occupancy; the mask supplies the ordinary occupancy. If \(e\notin E\), toggling that bit has first effect on output bit \(e+1\) by the preceding identity. If \(e\in E\), toggling exchanges which side contains the exponent, changing the difference up to sign by \(2^e(W_2+3W_4)\), evaluated on the two backgrounds omitting it. Since all weights are divisible by four, each background moment \(W_2,W_4\) is 1 modulo 8. The bracket is 4 modulo 8, so the first effect is at bit \(e+2\). Both first-effect positions are exact and independent of the background.

Process the output bits in increasing order. At bit \(j\), only inputs whose first effect is at \(j\) remain newly available. Later inputs cannot change this bit. Toggling any newly available input flips it, regardless of all others. A single new input is determined uniquely; with two there are at most two choices after matching the output. Two inputs first act together precisely when \(j-2\in E\) and \(j-1\notin E\), which happens once at each run end. At a bit with no new input one only checks a constraint. Therefore the number of surviving branches is at most \(2^k\) at every depth. A larger collection of distinct finite inputs would already be distinguished at some finite depth, a contradiction.

The exact replay checks the signed valuation identity, tests the deterministic completion algorithm on 19,682 nonempty exclusive assignments in positions 2 through 10, and exhausts every input of a ten-position unsigned mask modulo \(2^{14}\). It observes fibers of sizes 1, 2, 4 and 8 in the corresponding zero- through three-run classes. Its zero-collision test on the small exclusive assignments uses the cited canonical exclusion when the terminal orders coincide. [Integer replay](verify_common_decoder.cjs) · [Exact results](common-decoder-check.json)
