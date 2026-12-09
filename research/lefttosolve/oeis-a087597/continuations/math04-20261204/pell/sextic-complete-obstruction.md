# Exclusion of every signed sextic plateau with a quartic output index

This is an ordinary mathematical obstruction within the strict denominator-three polynomial plateau class. It is not a solution of the A087597 infinitude problem and has no Lean or official-checker receipt.

Use the [signed sextic construction](sextic-signed-construction.md). After choosing the signs of the centered input and output index, write
\[
 R=r_0+r_1X+r_2X^2+r_6X^6,\qquad
 S=b_0+b_1X-cX^2+b_3X^3+b_4X^4,
\]
where \(r_0>0\) is odd, \(b_0\ge0\), and \(r_2r_6\ne0\). If \(r_1=0\), the construction reduces to the cubic in \(X^2\), already excluded by the [complete cubic obstruction](../fresh-positive/cubic-complete-obstruction.md). Otherwise the support and nonnegative output coefficients force \(b_1,c,b_3,b_4>0\) and \(b_1b_4=cb_3\). Put \(y_0=2b_0+1\).

For \(1\le i\le8\), let \(E_i=-[X^i]R^2/8\) and \(B_i=5[X^i](S^2+S)\). Each \(B_i\) is the unsigned decimal difference word belonging to the signed word \(E_i\). In particular zero groups coincide. We use these exact identities:
\[
\begin{array}{c|c|c}
i&E_i&B_i/5\\\hline
1&-r_0r_1/4&y_0b_1\\
2&-(r_1^2+2r_0r_2)/8&b_1^2-y_0c\\
3&-r_1r_2/4&y_0b_3-2b_1c\\
4&-r_2^2/8&y_0b_4+2b_1b_3+c^2\\
6&-r_0r_6/4&b_3^2-2cb_4\\
7&-r_1r_6/4&2b_3b_4\\
8&-r_2r_6/4&b_4^2.
\end{array}
\]

## Signed-digit divisibility rules

For a nonzero signed group, put \(t=\min(v_2(E),v_5(E))\). Its unsigned group has exactly the same number of trailing decimal zeroes, the same primes attaining the smaller valuation, and
\[
 E/10^t\equiv \pm B/10^t\pmod {20}.
\]
The sign is chosen to match the lowest nonzero digit. Changing signs at higher digits changes the number by a multiple of 20. Consequently:

1. If \(v_2(E)\le v_5(E)+1\), then \(v_2(B)=v_2(E)\).
2. If \(v_5(E)<v_2(E)\), then \(v_5(B)=v_5(E)\).
3. If \(2^{h+1}5^h\mid E\), then \(2^{h+1}\mid B\), for every integer \(h\ge0\).
4. If \(10^h\mid E\), then \(10^h\mid B\).

The divisibility implications include \(E=B=0\). The exact-valuation implications are used only for nonzero input groups. These are the same rules used and independently reviewed in the [complete quintic obstruction](../fresh-positive/quintic-complete-obstruction.md).

## Initial restrictions

Integrality of groups 1, 2 and 6, together with odd \(r_0\), gives \(4\mid r_1,r_2,r_6\). The [polynomial coefficient restrictions](../fresh-positive/polynomial-coefficient-filters.md) give \(5\mid r_1,r_2\). When \(5\nmid r_6\), they also give \(5\mid r_0\).

Write \(r_1=4u\), \(r_2=4v\), \(r_6=4w\). Group 8 is even, so \(b_4\) is even. Group 4 is even, so its formula then implies that \(c\) is even. Group 3 is even, hence \(b_3\) is even. Comparing the parities of groups 1 and 2 now gives
\[
 b_1\equiv u\equiv v\pmod2.
\]
Group 6 is even on the unsigned side, so \(w\) is even. Therefore \(8\mid r_6\).

By [decimal-scale normalization](../fresh-positive/decimal-scale-normalization.md), it suffices to consider
\[
 |r_6|\in\{2,4,8\}\,10^J,\qquad 0\le J<6.
\]
Let \(K=v_2(r_6)\). Thus \(K-J\in\{1,2,3\}\) and \(3\le K\le8\).

## Excluding the phases with \(3\le K\le7\)

If \(K=3\), then \(v_2(E_6)=1\). Also \(v_5(E_6)\ge1\): this follows from \(J\ge1\), or from \(5\mid r_0\) when \(J=0\). Rule 1 forces \(v_2(B_6)=1\). But even \(b_3,c,b_4\) make \(4\mid B_6\), a contradiction.

Suppose henceforth \(K\ge4\), so \(J\ge1\). We have \(v_2(E_8)\ge4\) and \(v_5(E_8)\ge2\). Rules 3 and 4 give \(8\mid B_8\) and \(100\mid B_8\), hence \(4\mid b_4\) and \(5\mid b_4\). If \(v\) were odd, group 4 would have \(v_2(E_4)=1\) and \(v_5(E_4)\ge2\). Its unsigned formula is divisible by 4, a contradiction to rule 1. Thus
\[
 40\mid r_1,r_2,\qquad 2\mid b_1.
\]
Now \(v_2(E_3)\ge4\), \(v_5(E_3)\ge2\), so \(8\mid B_3\). Since \(8\mid2b_1c\) and \(y_0\) is odd, this gives \(8\mid b_3\).

For \(K=4\) or \(K=5\), the identity \(E_6=-r_0r_6/4\) gives \(v_2(E_6)=K-2\), while \(v_5(E_6)\ge J\ge K-3\). Rule 1 forces \(v_2(B_6)=2\) or 3. Yet \(8\mid b_3\), \(2\mid c\) and \(4\mid b_4\) give \(16\mid B_6\). Both phases are excluded.

For \(K=6\) or 7, \(J\ge3\). Group 8 then has valuations at least 7 and 4 at 2 and 5 respectively. Rules 3 and 4 imply \(32\mid B_8\) and \(10^4\mid B_8\), hence \(8\mid b_4\) and \(25\mid b_4\). Also group 4 has valuations at least 3 and 2, so \(8\mid B_4\). The other two terms of \(B_4/5\) are divisible by 8, and therefore \(4\mid c\). Now \(64\mid B_6\). On the other hand, rule 1 applied to group 6 gives \(v_2(B_6)=K-2\), which is 4 or 5. This is another contradiction.

## Excluding the last phase

It remains to treat \(K=8\), necessarily \(J=5\), so \(|r_6|=800000\). The previous arguments still give
\[
 40\mid r_1,r_2,\qquad 2\mid b_1,\quad4\mid c,\quad8\mid b_3.
\]
Group 8 has \(v_2(E_8)\ge9\), \(v_5(E_8)\ge6\). Rules 3 and 4 give \(128\mid B_8\) and \(10^6\mid B_8\), so
\[
 16\mid b_4,\qquad125\mid b_4.
\]
Group 6 has exact 2-adic valuation 6 and 5-adic valuation at least 5. Hence \(v_2(B_6)=6\). Since \(128\mid2cb_4\), its displayed formula forces
\[
 v_2(b_3)=3.
\]

If \(v_5(r_2)=1\), then \(v_5(E_8)=6<v_2(E_8)\), giving \(v_5(B_8)=6\). This is impossible because \(B_8=5b_4^2\) has odd 5-adic valuation. Thus \(v_5(r_2)\ge2\). Now group 3 has \(v_2(E_3)\ge4\) and \(v_5(E_3)\ge3\), so rule 3 with \(h=3\) gives \(16\mid B_3\). But
\[
 B_3=5(y_0b_3-2b_1c)
\]
has exact 2-adic valuation 3: \(y_0\) is odd, \(v_2(b_3)=3\), and \(16\mid2b_1c\). This final contradiction excludes the last phase.

## Consequence and scope

Every signed sextic of the displayed support is impossible, with no bound on terminal values, coefficients or decimal shifts. The \(r_1=0\) case is covered by the complete cubic obstruction. Combining this with the [output-degree support partition](output-degree-partition.md), the complete cubic and quintic obstructions excludes every strict denominator-three plateau having an output index of degree four, at every positive leading coefficient.

The previously completed numerical search through output leading coefficient 400 remains an independent computational check; it is not used in this proof. Quartic input polynomials with a cubic output index, other degree profiles, and nonpolynomial decimal constructions are not settled here. The registered A087597 infinitude statement remains unproved.

The coordinator derived the phase reduction through the last case. The independent mathematical reviewer supplied the final group-3 contradiction and rederived the prerequisites. A separate review of this written proof is required before including this new theorem in a publication checkpoint.
