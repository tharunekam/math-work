# Reverse cardinality in the narrow adjacent-moment problem

**Theorem.** Let \(S,T\) be finite sets of distinct positive weight exponents. Suppose \(T\ne\varnothing\), \(R=\min T\) and \(T\subseteq[R,2R)\). A collision \(W_1(S)=W_3(T)\) necessarily satisfies
\[
                    \boxed{\quad 3|T|\le16(|S|+2)^3.\quad}                 \tag{1}
\]
There is no parity, adjacency, ordinary-height, or cardinality assumption in (1). It bounds the *exceptional* cardinality using only the ordinary cardinality; the direction matters.

In particular **every odd ordinary cardinality \(c\le175\) is excluded in the registered narrow H2, with no bound whatsoever on the exceptional cardinality or either height**. Indeed (1) gives \(n=|T|\le29,574,576\); the existing [narrow theorem through 30,000,001, immutable commit](https://github.com/tharunekam/math-work/tree/70a30680004463ffad432e6d67238088cbd34a2e/research/math-fleet/workers/w403/adjacent-moments/leading-term) excludes all odd \(3\le n\le30,000,001\) for arbitrary odd \(S\). Its case range was established by the root agent independently of the reverse inequality here. The new conclusion applies without requiring a particular run pattern. The earlier [small ordinary census](SmallOrdinaryOrders.md) allowed arbitrary spans but had a finite exceptional-cardinality ceiling; this result removes that ceiling for narrow supports. The full registered narrow H2 for larger \(c\) and the wide H1 remain open.

Throughout, the canonical index \(i\) corresponds to the positive exponent \(i+1\). A registered window \([r,2r]\) on indices therefore becomes \([r+1,2(r+1))\) on exponents. Raising the lower endpoint to the actual minimum keeps the window valid. The original adjacent-support question is due to @kamijyojapan, and the weighted-moment representation to @RoaringRagnar. The existing linear and nonlinear prefix formulas and preceding bounds remain their respective authors' contributions. The new result uses a sparse signed representation of the two low nonlinear words to bound the number of exceptional bits in the reverse direction. The descent agent independently checked the expansion, digit transitions, factorial constants and endpoint cases.

## The two exact low-word identities

Set \(M=2^R\). Let \(x=\sum_{e\in T}2^{e-R}\), so \(x\) is odd and \(0<x<M\). Put \(P=3x<3M\), and let \({\rm bits}(z)\) denote the locations of the ones in a nonnegative integer \(z\). For such an integer define its binary power sums
\[
 \sigma(z)=\sum_{i\in{\rm bits}(z)}4^i,\qquad
 \kappa(z)=\sum_{i\in{\rm bits}(z)}8^i.
\]
Write \(e_k(z)\) for the elementary coefficient of degree \(k\) in the weights \(2^i\) at those locations.

The existing [forced linear prefix](../prefix-cardinality/PrefixCardinality.md) says that the bits of the ordinary mask below exponent \(2R+2\) are exactly those of \(MP\). Indeed equality forces the same least weight on both sides, and terms of degree at least two vanish modulo \(2^{2R+2}\): the smallest two distinct exponents sum to at least \(2R+1\), and both factorial coefficients are even. Since \(P<3M\), this is the entire mask \(MP\), with no omitted carry. Consequently the remaining ordinary weights are exactly \(M^2\,2^i\) at the bits of a nonnegative integer \(Y\) divisible by four. \(Y\) may have arbitrarily high bits. Write
\[
 p=\operatorname{popcount}(P),\qquad h=\operatorname{popcount}(Y),\qquad c=p+h .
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
This proves (1).

## Effective finite decision for each fixed ordinary cardinality

For fixed odd \(c\), (1) leaves finitely many odd exceptional cardinalities. For each unequal terminal pair \(c\ne n+2\), put \(U=\operatorname{oddpart}(\max(c,n+2)!/\min(c,n+2)!)>1\). The existing [odd-part gap](../leading-term/UnboundedRuns.md), or its [sharpened version](OrderSensitiveRunBound.md), excludes \(2^R>U\). Thus a possible collision has \(R\le\lfloor\log_2U\rfloor\). The entire exceptional support then lies in a bounded finite interval. The equal terminal pair is already excluded by @YizhiJiao's canonical theorem. For any surviving \(T\), its ordinary moment target \(N=W_3(T)\) is a fixed positive integer. The single top ordinary monomial gives \(c!\,2^{\sum S}\le N\), so every ordinary exponent is also bounded. This gives a terminating decision for the registered narrow residual for *each specified* ordinary cardinality, without any prior bound on exceptional cardinality or exponent height. It does not establish that all such decisions reject, or settle the wide residual.

## Exact replay

The [standalone verifier](verify_reverse_narrow_cardinality.cjs) constructs 3,072 actual equality-compatible **prefixes**, not invented equal finite moments: it evaluates \(W_3(T)\), starts with the forced linear \(P\), and computes each successive ordinary bit directly from the numerical \(W_1\) difference until equality modulo \(M^4\) is obtained. It checks (2)–(3) independently against these values, all digit positions including boundary starts, and the signed-power count bounds. At smaller sizes 1,536 moments are separately regenerated by literal subset expansion. It also exhausts all 32 neighborhoods for the base-four run-start test and 81,924 signed one-bit additions/subtractions at fixed truncations. The [exact receipt](reverse-narrow-cardinality-check.json) records the totals, including 1,280 tested terminal-boundary starts. This is a mathematical proof with exact computational checks, not a new original-checker verdict or signed filing.
