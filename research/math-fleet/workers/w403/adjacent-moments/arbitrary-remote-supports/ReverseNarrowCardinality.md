# Reverse cardinality in the narrow adjacent-moment problem

**Theorem.** Let \(S,T\) be finite sets of distinct positive weight exponents. Suppose \(T\ne\varnothing\), \(R=\min T\) and \(T\subseteq[R,2R)\). A collision \(W_1(S)=W_3(T)\) necessarily satisfies
\[
                    \boxed{\quad 6|T|\le b_4^3+24b_4^2+41b_4+36,\qquad b_4=|S\cap[0,4R)|.\quad}                 \tag{1}
\]
There is no parity, adjacency, ordinary-height, or cardinality assumption in (1). It bounds the *exceptional* cardinality using only the number of ordinary marks below \(4R\); the total ordinary cardinality can be arbitrarily large.

In particular **a registered narrow collision would require at least 836 ordinary marks below \(4R\)**, even if both total cardinalities and both heights are unbounded. For \(b_4=835\), (1) gives \(n=|T|\le99,825,091\); at \(836\) it gives \(100,180,812\). The prior [narrow theorem through 100,000,001, immutable source](https://github.com/tharunekam/math-work/blob/72a453c6a74ed6cc9a339d49e28269f95e7636b5/research/math-fleet/workers/w403/adjacent-moments/leading-term/hundred-million/HundredMillion.md) excludes all registered odd exceptional counts through that threshold for arbitrary odd ordinary supports. The two independent 66,666,667-order factorial traversals are the root agent's work. The [earlier 30,000,001 theorem](https://github.com/tharunekam/math-work/tree/70a30680004463ffad432e6d67238088cbd34a2e/research/math-fleet/workers/w403/adjacent-moments/leading-term) already gave exclusion through 556 local ordinary marks. The present argument does not require a particular run pattern. The earlier [small ordinary census](SmallOrdinaryOrders.md) permitted arbitrary exceptional span but a finite exceptional-count ceiling. The full registered narrow H2 and wide H1 remain open; the last mathematical section gives a local inequality for the wide H1 with arbitrary tails.

Throughout, the canonical index \(i\) corresponds to the positive exponent \(i+1\). A registered window \([r,2r]\) on indices therefore becomes \([r+1,2(r+1))\) on exponents. Raising the lower endpoint to the actual minimum keeps the window valid. All reverse bounds below actually need only \(W_1(S)\equiv W_3(T)\pmod {2^{4R}}\) (or \(2^{3R}\) for the lower row); a lower ordinary least exponent would already contradict the congruence on its first bit. Thus they also bound the number of marks in the unique recursively decoded ordinary prefix, whether or not the two finite moments ever agree exactly. The original adjacent-support question is due to @kamijyojapan, and the weighted-moment representation to @RoaringRagnar. The existing linear and nonlinear prefix formulas and preceding bounds remain their respective authors' contributions. The new result uses a sparse signed representation of the two low nonlinear words to bound the number of exceptional bits in the reverse direction. The descent agent independently checked the expansion, digit transitions, factorial constants and endpoint cases.

## The two exact low-word identities

Set \(M=2^R\). Let \(x=\sum_{e\in T}2^{e-R}\), so \(x\) is odd and \(0<x<M\). Put \(P=3x<3M\), and let \({\rm bits}(z)\) denote the locations of the ones in a nonnegative integer \(z\). For such an integer define its binary power sums
\[
 \sigma(z)=\sum_{i\in{\rm bits}(z)}4^i,\qquad
 \kappa(z)=\sum_{i\in{\rm bits}(z)}8^i.
\]
Write \(e_k(z)\) for the elementary coefficient of degree \(k\) in the weights \(2^i\) at those locations.

The existing [forced linear prefix](../prefix-cardinality/PrefixCardinality.md) says that the bits of the ordinary mask below exponent \(2R+2\) are exactly those of \(MP\). Indeed equality forces the same least weight on both sides, and terms of degree at least two vanish modulo \(2^{2R+2}\): the smallest two distinct exponents sum to at least \(2R+1\), and both factorial coefficients are even. Since \(P<3M\), this is the entire mask \(MP\), with no omitted carry. Consequently the remaining ordinary weights are exactly \(M^2\,2^i\) at the bits of a nonnegative integer \(Y\) divisible by four. The actual upper mask may have arbitrarily high bits. For the proof truncate \(Y\) modulo \(M^2\): all omitted ordinary weights are divisible by \(M^4\) and cannot influence either identity. Write
\[
 p=\operatorname{popcount}(P),\qquad h=\operatorname{popcount}(Y),\qquad c=p+h=b_4 .
\]

Expand the two actual moments modulo \(M^4\). A singleton from the upper ordinary word has weight divisible by \(M^2\); two such singletons have product divisible by \(M^4\). This gives
\[
\begin{aligned}
W_1(S)&\equiv 1+MP+M^2(Y+2e_2(P))
                    +M^3(2PY+6e_3(P)),\\
W_3(T)&\equiv 1+3Mx+12M^2e_2(x)+60M^3e_3(x).
\end{aligned}
\]
Cancel the common linear term, divide by \(M^2\), and use
\(2e_2(z)=z^2-\sigma(z)\) and \(6e_3(z)=z^3-3z\sigma(z)+2\kappa(z)\).
Reduction modulo \(M\) gives
\[
             18\sigma(x)\equiv3\sigma(P)-P^2-3Y\pmod M.                    \tag{2}
\]
Keeping the next word and clearing odd denominators with 27 gives
\[
\begin{aligned}
162\sigma(x)\equiv{}&27\sigma(P)-9P^2-27Y\\
 &+M\big[-17P^3-270P\sigma(x)+540\kappa(x)
                    +81P\sigma(P)-54\kappa(P)-54PY\big]\pmod{M^2}.          \tag{3}
\end{aligned}
\]
For a direct coefficient check, the cubic difference before multiplication by 27 is \(60e_3(x)-6e_3(P)-2PY\). Substitution of \(x=P/3\) gives exactly the bracket in (3).

## Two binary counting lemmas

1. Modulo \(2^L\), the standard \(L\)-bit representative of a sum of \(K\) signed powers of two has at most \(K\) maximal one-runs. Starting at zero, adding a power changes one zero to one, possibly after removing a consecutive run of ones in a carry. Subtracting a power gives the reversed operation. Each operation creates at most one additional run; at the upper boundary a carry is discarded, not wrapped into the least significant bit. Thus the number of internal transitions is at most \(2K\).

2. For \(x_i\in\{0,1\}\) the bits of \(x\), any initial interval containing \(s\) ones in \(r\) runs has \(s\le p+r\), where \(p=\operatorname{popcount}(3x)\). Within a run \([a,b]\) of length at least two, the binary addition \(3x=x+2x\) has complementary output bits at \(a,a+1\). If the carry into \(a\) is \(v\), those two bits are \(1-v,v\); the outgoing carry at \(a+1\) is one. All subsequent positions through \(b\) therefore output one. Each such run supplies at least its length minus one bits of \(P\). The same inequality for a singleton is immediate. This argument is valid for a run truncated at the right endpoint, since no higher bit influences any lower one.

## Bounding the low half of the exceptional mask

Let \(l\) count the occupied exceptional bits \(i\) satisfying \(2i<R\), and let \(r_0\) count the corresponding runs. Rewrite the right-hand side of (2) as \(2\sigma(P)-2e_2(P)-3Y\). It uses at most
\[
                         K_1=p+\binom p2+2h
\]
signed powers of two. Thus the \(R\)-bit word of \(18\sigma(x)\) has at most \(K_1\) one-runs.

The two summands \(18\sigma(x)=2\sigma(x)+16\sigma(x)\) occupy opposite parities; no carries occur. Its bits at \(2i+1,2i+2\) are \(x_i,x_{i-1}\), with missing negative indices taken as zero. Each exceptional run-start in the low half therefore gives a distinct \(1\)-to-\(0\) transition, except possibly the largest low-half index where the second position crosses the truncation. Hence \(r_0\le K_1+1\). Lemma 2 yields
\[
                           l\le p+K_1+1.                                   \tag{4}
\]
No estimate on the width or the location of the exceptional runs was used.

## Bounding the complete exceptional mask

On the right of (3), only the bits \(2i<R\) can contribute to \(M\sigma(x)\) or \(M\kappa(x)\) modulo \(M^2\). In the cubic combination involving only \(P\), write \(a_i=2^i\) for its set-bit weights. Its terms are
\[
 -17P^3+81P\sigma(P)-54\kappa(P)
 =10\sum_i a_i^3+30\sum_{i\ne j} a_i^2a_j-102e_3(P).
\]
The coefficients \(10,30,102\) have binary populations \(2,4,4\). The constant portion of (3) costs at most \(2p+2\binom p2+4h\) signed powers, since it is \(18\sigma(P)-18e_2(P)-27Y\). The remaining coefficients \(270,540,54\) each have population four. Thus the entire right side of (3) modulo \(M^2\) uses at most
\[
 K_2=4p+5p(p-1)+4\binom p3+4(p+1)(l+h)
\]
signed powers. From (4) and \(p+h=c\) we have \(l+h\le\binom c2+3c+1\), so
\[
                  3K_2\le8c^3+45c^2+43c+12.                              \tag{5}
\]

Now \(162=2(1+4^2+4^3)\). Before the final left shift by one, the base-four digits of \(162\sigma(x)/2\) are
\[
                         d_i=x_i+x_{i-2}+x_{i-3}\in\{0,1,2,3\}.
\]
Again there are **no carries**. Each digit \(d_i=1\) or \(2\) contains one binary transition internally. At an exceptional run-start \(x_i=1,x_{i-1}=0\), either \(d_i\in\{1,2\}\), or \(d_i=3\), in which case
\[
                    d_{i+1}=x_{i+1}+x_{i-1}+x_{i-2}=1+x_{i+1}\in\{1,2\}.
\]
Distinct run-starts are separated by at least two indices, so their windows \(\{i,i+1\}\) do not overlap. Whenever \(i\le R-3\), both candidate base-four digits lie wholly within the \(2R\)-bit word after the left shift. At most two last positions \(R-2,R-1\) need be discarded. This covers \(R=1,2\) as well. Lemma 1 now bounds the total number of exceptional runs by \(2K_2+2\). Lemma 2 with the entire mask gives
\[
 n\le p+2K_2+2,\qquad
 3n\le16c^3+90c^2+89c+30\le16(c+2)^3.
\]
This is the earlier cubic bound. The next elimination sharpens its leading coefficient by a factor of eight.

## Eliminate the mixed term before counting

Because the bracket in (3) is multiplied by \(M\), the lower equation (2) can be used *inside* that bracket. Substitute
\[
 -270 P\sigma(x)=-15P(18\sigma(x))\equiv -15P(3\sigma(P)-P^2-3Y)\pmod M .
\]
The resulting bracket is exactly
\[
 -2P^3+36P\sigma(P)-54\kappa(P)-9PY+540\kappa(x).
\]
The first three terms expand as
\[
 -20\sum_i a_i^3+30\sum_{i\ne j}a_i^2a_j-12e_3(P),
\]
with absolute binary populations \(2,4,2\). The constant portion of (3) is unchanged, \(9PY\) costs at most \(2ph\) signed powers, and the last term costs at most \(4l\). Therefore we may replace \(K_2\) in the same transition bound \(n\le p+2K_2+2\) by
\[
 K'_2=4c+5p(p-1)+2\binom p3+2ph+4l.
\]
By (4), \(l\le2c+\binom p2+1\). Also
\(7(c(c-1)-p(p-1))-2ph=(c-p)(7c+5p-7)\ge0\), since \(p\ge1\). Thus
\[
 K'_2\le12c+4+7c(c-1)+2\binom c3
        =\frac{c^3+18c^2+17c+12}{3}.
\]
Using unoriented transitions, this proves \(3n\le2c^3+36c^2+37c+30\), and also \(3n\le2(c+6)^3\). The precise bound is \(29,804,959\) at \(c=349\) and \(30,311,785\) at \(c=351\). The earlier [immutable version](https://github.com/tharunekam/math-work/commit/5f16202b6e90c392c6b176908533884de3365e24) established the narrower range through \(c=175\). Both the original and eliminated rows are verified in the replay below.

## Charge downward transitions and order the positive two-bit blocks

Every exceptional start, except at the same two terminal positions, produces a **downward** internal binary transition in its disjoint two-digit window. If \(d_i=1\), its low-to-high bits are \(1,0\). If \(d_i=2,3\), its high bit is one. Since \(x_{i-1}=0\), the next digit \(d_{i+1}=x_{i+1}+x_{i-2}\) is at most two. If even, its low bit is zero, so there is a downward transition across the boundary; if odd, it equals one and has its own internal downward transition. The number of such transitions never exceeds the number of one-runs. This immediately improves the preceding inequality to \(n\le p+K'_2+2\).

A second improvement uses the precise cubic coefficient. For the usual \(L\)-bit representative let \(r(z)\) be its number of one-runs. When summands are inserted in **nonincreasing order of their least binary position**, a positive summand \(3\cdot2^k\) increases \(r\) by at most **one**, provided all existing summands are divisible by \(2^k\). To see this, discard the \(k\) common low zeros; it suffices to add 3 to \(4u+s\) at any remaining fixed width. We have
\[
 r(4u)=r(u),\qquad r(4u+1)=r(u)+1,\qquad
 r(4u+2)=r(4u+3)=r(u)+1-[u\ {\rm odd}].
\]
If \(u\) is odd, adding one cannot increase its run count: its trailing one-run disappears and at most one new one-run appears. For even \(u\) the general bound is \(r(u+1)\le r(u)+1\). Substitution for \(s=0,1,2,3\) proves the assertion, including wrap at the top; word widths one and two can also be checked directly. The order is essential: adding 12 to 30 increases the number of one-runs by two. Also \(|r(z)-r(-z)|\le1\) modulo \(2^L\): if \(z\ne0\), two's-complement negation preserves all bits through the least one and complements every higher bit. The runs of equal digits above that one alternate, with at most one unmatched run.

Negate the entire reduced right side. Its constant portion is \(-18\sigma(P)+18e_2(P)+27Y\). In the bracket its cubic part becomes \(20\sum a_i^3-30\sum_{i\ne j}a_i^2a_j+12e_3(P)\). Represent \(27=32-4-1\), \(30=32-2\), and \(540=512+32-4\). Every distinct triple now gives **one** positive block \(3\cdot2^k\); all other atoms are signed powers. Sort the combined list by decreasing least position and omit atoms beyond the word. Every partial word satisfies the divisibility needed at the next step, even at a tie. Thus the negative of the \(2R\)-bit word has at most
\[
 K=4p+3p(p-1)+\binom p3+3h+2ph+3l
\]
one-runs. The first two sections above justify counting \(l\) even though only \(\kappa(x)\) remains in the bracket. Using \(l\le2c+\binom p2+1\), and
\((9/2)[c(c-1)-p(p-1)]\ge2p(c-p)\), gives
\[
 K\le10c+3+\tfrac92c(c-1)+\binom c3
   =\frac{c^3+24c^2+35c+18}{6}.
\]
The two's-complement comparison and downward-start argument give \(n\le p+K+3\). This proves (1). At \(c=555\) the integral bound is \(29,728,211\); at the next odd order \(557\) it is \(30,046,257\).

## Interpolating the width: a quadratic bound in the inner half-window

Let \(b_3=|S\cap[0,3R)|\) and let \(w=\max T-R+1\) be the width in exponent positions and \(L=\lceil R/2\rceil\). Equation (4) counts *all* exceptional set bits below \(L\). Since at most \(\max(0,w-L)\) positions remain and only the bits \(Y\bmod M\) enter (2), we may replace \(h\) there by \(h_3=\operatorname{popcount}(Y\bmod M)\). All forced \(MP\) marks lie below \(3R\), also at \(R=1\) where \(P=3\). Hence \(p+h_3=b_3\), and \(p+K_1+1=2b_3+\binom p2+1\) with this localized \(K_1\). We have the independent bound
\[
 n\le\binom{b_3+2}{2}+\max(0,w-L).
\]
For \(w\le\lceil R/2\rceil\), the bound is quadratic even though either support can have unbounded height. It gives \(n\le29,996,385\) at \(b_3=7,744\); the next local count \(7,745\) yields \(30,004,131\). Thus the foregoing 30,000,001 theorem excludes every registered collision with at most \(7,744\) ordinary marks below \(3R\) throughout this half-window, without requiring any bound on either total count. With the verified 100,000,001 theorem, **at least 14,141 ordinary marks below \(3R\)** are necessary in the inner half-window: at \(b_3=14,140\) the bound is \(99,991,011\), and at \(14,141\) it is \(100,005,153\). More generally, if a certified narrow census excludes all odd \(n\le N_0\) at arbitrary odd \(c\), substitute its \(N_0\) into either displayed cardinality bound. This makes the dependence on the earlier independent computation explicit.

## Effective finite decision for each fixed local ordinary count

Fix the local count \(b_4\), with no bound on total ordinary count \(c_{\rm all}=|S|\). By (1) there are finitely many possible registered exceptional counts \(n\ge5\). In any collision the common least exponent is \(R\). If \(c_{\rm all}\ge2n\), then \(W_1(S)\ge c_{\rm all}!\,2^{c_{\rm all}R}\ge(n+2)!\,2^{2nR}>W_3(T)\), by the normalized upper bound below. Thus \(c_{\rm all}\le2n-1\). In the remainder of this section write \(c=c_{\rm all}\). The singleton ordinary case is immediate because its only exponent would be \(R\), so \(W_1=1+2^R<W_3(T)\). Consequently it suffices to take odd \(c\ge3\). For each unequal terminal pair \(c\ne n+2\), put \(U=\operatorname{oddpart}(\max(c,n+2)!/\min(c,n+2)!)>1\). The existing [odd-part gap](../leading-term/UnboundedRuns.md), or its [sharpened version](OrderSensitiveRunBound.md), excludes \(2^R>U\). Thus a possible collision has \(R\le\lfloor\log_2U\rfloor\). The entire exceptional support then lies in a bounded finite interval. The equal terminal pair is already excluded by @YizhiJiao's canonical theorem. For any surviving \(T\), its ordinary moment target \(N=W_3(T)\) is a fixed positive integer. The single top ordinary monomial gives \(c!\,2^{\sum S}\le N\), so every ordinary exponent is also bounded. This gives a terminating decision for the registered narrow residual for *each specified number of ordinary marks below* \(4R\), without any prior bound on exceptional cardinality or exponent height. It does not establish that all such decisions reject, or settle the wide residual.


A convenient explicit height bound follows. Put \(N=\lfloor(b_4^3+24b_4^2+41b_4+36)/6\rfloor\), \(Q=\max(2N,N+2)\), and \(L=\lceil\log_2(\max(2,Q))\rceil\). Since \(U\le Q!\le2^{QL}\), we have \(R\le QL\), hence \(\max T<2QL\). The exceptional top monomial times its normalized reciprocal moment is \(W_3(T)=((n+2)!/2)\,2^{\sum T}A_{n+2}(T)<(n+2)!\,2^{\sum T}\): indeed the elementary reciprocal masses satisfy \(\sum_j e_j\le\prod_{i\ge1}(1+2^{-i})<e\), and dividing all positive-degree terms by at least \(n+2\ge3\) gives \(A_{n+2}(T)<1+(e-1)/3<2\). Therefore every possible ordinary exponent is \(<(2N+1)QL\). These bounds depend only on the local ordinary count, not on the total counts. In particular \(R=O(b_4^3\log(2+b_4))\), and the maximum possible ordinary or exceptional height is \(O(b_4^6\log(2+b_4))\). In the inner half-window the corresponding exponents are 2 and 4 with \(b_3\) in place of \(b_4\). Thus bounded local occupancy gives an effective finite search even with both total cardinalities initially unrestricted. No claim is made that this search has been performed for each possible occupancy.

## The wide registered residual: an unrestricted local inequality

The low-word argument also gives a restriction on **arbitrary finite supports**, with no window assumption at all. Let \(R=\min T\); for a collision it is also \(\min S\). Put
\[
 n_0=|T\cap[R,2R)|,\quad z=|T\cap[2R,4R)|,\quad c=|S\cap[R,4R)|.
\]
Then
\[
 \boxed{\quad 6n_0\le c^3+24c^2+53c+90+18(c+3)z.\quad}                 \tag{6}
\]
In particular if \(T\) has no marks in \([2R,4R)\), **the sharper narrow inequality (1) holds for \(n_0,c\)**: simply erase *all* marks at or above \(4R\) from both sides of the congruence modulo \(M^4\). One cannot apply the earlier complete narrow exact-equality census to the truncated sets, since equality of the full moments does not imply equality after erasing the two tails. Equation (6) does not require such erasure or any upper-tail cardinality assumption. This advances the necessary conditions in the wide registered H1 without proving that full leaf.

Here is the full calculation. This time split both supports at \(2R\). The lower exceptional mask is \(Mx\), \(0<x<M\), and the upper exceptional mask is \(M^2Z\), with \(Z\) truncated modulo \(M^2\); it can have bits at zero and one. Write \(3x=P+tM\), \(0\le P<M\), \(t\in\{0,1,2\}\). Equality mod \(M^2\) says the lower ordinary mask equals \(MP\); write its upper mask \(M^2Y\), also truncated modulo \(M^2\). As before \(p=\operatorname{popcount}P\), \(h=\operatorname{popcount}Y\), \(c=p+h\). The two exact moments mod \(M^4\) become
\[
\begin{aligned}
 W_1&\equiv1+MP+M^2(Y+2e_2(P))+M^3(2PY+6e_3(P)),\\
 W_3&\equiv1+3Mx+M^2(3Z+12e_2(x))+M^3(12xZ+60e_3(x)).
\end{aligned}
\]
Thus the first nonlinear row is
\[
 18\sigma(x)\equiv3\sigma(P)-P^2-3Y+9Z+3t\pmod M .
\]
In the \(162\sigma(x)\) row, before eliminating the mixed term, replacing \(3x\) by \(P+tM\) adds \(36Pt\) inside the old bracket through the quadratic term, while \(12xZ\) adds \(108PZ\). The constant terms gain \(81Z+27t\). Substitution of \(-15P\) times the first row in place of \(-270P\sigma(x)\) now gives
\[
\begin{aligned}
162\sigma(x)\equiv{}&27\sigma(P)-9P^2-27Y+81Z+27t\\
 &+M[-2P^3+36P\sigma(P)-54\kappa(P)-9PY+540\kappa(x)-27PZ-9Pt]
 \pmod{M^2}.
\end{aligned}
\]
All locations in the earlier proof that count bits of \(P\) only examine the first \(R\) positions of \(3x\), so using the truncated \(P\) loses nothing. The low-half bound becomes \(l\le2c+\binom p2+2z+3\), since the added \(9Z\) costs \(2z\) signed atoms and \(3t\), with \(t=0,1,2\), costs at most two. In the previous packed bound this adds \(6z+6\) via \(3l\). In the negative second row the extra terms \(81Z,27t,27PZ,9Pt\) have combined cost at most \(3z+3+3pz+2p\). Relative to (1), \(K\) therefore rises by at most \((3p+9)z+2p+9\), yielding (6) since \(p\le c\). The lower row alone also gives
\[
 |T\cap[R,R+\lceil R/2\rceil)|\le\binom{b_3+2}{2}
             +2|T\cap[2R,3R)|+2 ,
\]
because marks at or above \(3R\) do not enter that row.

An additional 4,088 unrestricted fixtures construct ordinary masks by decoding the literal modular moment targets with upper exceptional marks allowed; 3,575 have nonempty upper words and 2,728 have nonzero carry \(t\). All 473,225 atom insertions reproduce the full negative word. The fixtures also test 4,088 independent remote-tail additions and 738 literal subset-moment evaluations. These tests and the algebra are independent of the finite factorial census.

## Exact replay

The [standalone verifier](verify_reverse_narrow_cardinality.cjs) constructs 3,072 actual equality-compatible **prefixes**, not invented equal finite moments: it evaluates \(W_3(T)\), starts with the forced linear \(P\), and computes each successive ordinary bit directly from the numerical \(W_1\) difference until equality modulo \(M^4\) is obtained. It checks (2)–(3) and their mixed-term elimination independently against these values, all digit positions including boundary starts, and the signed-power count bounds. At smaller sizes 1,536 moments are separately regenerated by literal subset expansion. It also exhausts all 32 neighborhoods for the base-four run-start test and 81,924 signed one-bit additions/subtractions at fixed truncations. The [exact receipt](reverse-narrow-cardinality-check.json) records the totals, including 1,280 tested terminal-boundary starts. Across the fixtures, 6,144 independent moment comparisons check that deleting ordinary marks at or above the three-word cutoff preserves the first three words, and adding three remote ordinary marks at or above the four-word cutoff preserves all four. A separate replay of the fully expanded negative word reconstructs all 3,072 words from the sorted signed atoms; every one of its 395,597 insertion steps satisfies the stated divisibility and run-count bound. The directed transition is checked at 8,704 individual run-start windows and the modular positive-block/complement claims at all 32,766 words of widths one through 14. Six longer genuine congruence fixtures use \(x=(2^w+1)/3\), \(R=w\in\{33,65,129,257,513,1025\}\). They have only two ordinary linear marks despite 17 through 513 exceptional marks, each with the required \(1101\) pattern. The ordinary prefix is decoded directly from modular elementary moments, with no appeal to a global equality. At \(R=1025\) it has 769 ordinary marks below \(3R\) and 1,311 below \(4R\). These are verification examples, not additional claims of prior-research priority. This is a mathematical proof with exact computational checks, not a new original-checker verdict or signed filing.
