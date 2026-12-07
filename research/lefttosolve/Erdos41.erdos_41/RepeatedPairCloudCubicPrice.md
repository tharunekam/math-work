# A coefficient-two test from two repeated pair-label windows

Let \(A=\{f(0)<f(1)<\cdots\}\) be a repetition-permitted \(B_3\) row of nonnegative integers. For any positive integer \(n\), suppose a pattern \(S\) containing \(6n^2\) distinct offsets in \([0,W]\) occurs at two distinct translates inside \(2A\), and \(W+1<4n^3\). Then
\[
                       f(n-1)>2n^3.
\]
The translates may overlap, and the constituent site pairs can occur anywhere in the row. The same condition for arbitrarily large \(n\) forces cofinally many one-based ranks to exceed their doubled cubic deadline.

More generally, if a repeated pattern has a nontrivial equal pair sum, addition \(A\times S\to\mathbb Z\) is injective. Indeed, failure gives a nonzero common difference between \(S\) and \(A\). The exact recurrence theorem then places the entire pattern in one translate of \(A\), contradicting its equal pair sum by the Sidon property. For offsets in \([0,W]\) and sites in \([0,H]\), this gives \(m n\le H+W+1\) for every choice of \(m\) offsets and \(n\) sites.

In the coefficient-two statement take \(m=6n^2\) and use disjoint halves of the pattern. The pair sums with first endpoint in the first half and second endpoint in the second half give \((3n^2)^2\) pairs in \([0,2W]\). Since \(2W+1<(3n^2)^2\), two distinct pairs have the same sum. Injectivity of addition to the first \(n\) actual sites now gives \(6n^3\le f(n-1)+W+1\). The assumed upper width gives the strict threshold. In the general real-coefficient heuristic the optimal direct-window parameters for coefficient \(D\) are \(m=3Dn^2,\ W+1<2Dn^3\); they correspond to \(m^3/W^2\) tending to \(27D/4\). The integer \(D=2\) theorem avoids rounding.

**Four-term relations on the actual sites.** Suppose a noncanonical pattern \(S\), \(|S|=m\ge2\), has occurrence set \(T\) with \(|T|\ge2\). Here noncanonical means that \(S\) is not contained in any translate of \(A\). Neither \(S-S\) nor \(T-T\) then meets \((A-A)\setminus\{0\}\), by the full rectangle classification. For each cell \((s,t)\), write \(t+s=a_{st}+b_{st}\) with \(a_{st},b_{st}\in A\). Two cells in one row cannot share a site, for their difference would be a site gap; the same holds in one column. Repeated sites within one cell are allowed. A site can therefore occur in at most \(m\) rows; one row uses at most \(2m\) sites, so meets at most \(2m(m-1)\) other rows. Greedy selection on any \(\ell\) given rows yields at least \(\lceil \ell/(2m(m-1)+1)\rceil\) rows whose site supports are mutually disjoint. Infinite occurrence gives infinitely many such rows.

After selecting \(k\) such rows, all \(mk\) cell vectors \(v_{st}=\mathbf e_{a_{st}}+\mathbf e_{b_{st}}\) have pairwise disjoint supports in the free rational vector space on the actual sites. For fixed base indices \(s_0,t_0\), the \((m-1)(k-1)\) vectors
\[
       v_{st}+v_{s_0t_0}-v_{s t_0}-v_{s_0t}
       \qquad (s\ne s_0,\ t\ne t_0)
\]
are linearly independent four-term sum relations of the integer row. Equality after evaluating site basis vectors follows from the rectangle identity for \(s+t\). The coefficient of a site from the nonbase cell \((s,t)\) tests that vector alone, so all coefficients of a rational dependence must vanish. Each relation uses disjoint supports on its two sides. This gives explicit independent families even when some cells are diagonal pairs.

`RecurrentPatternPrice.direct`, `.collision_of_width`, and `.windows`, and `RecurrentPatternTwo.two` and `.cofinal` were checked against Lean 4.33.1 with fatal warnings. The receipt is `receipts/pair-pattern-price-kernel-6f4bb968.json`. The executable witness `verify_recurrent_pair_price.mjs` constructs 97 actual sites, independently checks all 156849 unordered triple sums, and finds two 24-label translates inside \(2A\) of width 30. It has \(f(1)=94>16\).

The remaining coefficient-two problem is to derive a dense repeated window, or another rank-two obstruction, for every row with a proposed global doubled-cubic cap. The four-term relation statement is a written proof.
