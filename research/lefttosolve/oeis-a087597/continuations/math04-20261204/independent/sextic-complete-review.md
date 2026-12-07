# Complete exclusion of the signed sextic with quartic output index

There is no genuine denominator-three plateau identity with a degree-six input numerator and a degree-four triangular output index. In the branch with a nonzero linear input coefficient, the coordinator's phase argument excludes all normalized leading magnitudes except \(800{,}000\). The third decimal group rules out this remaining magnitude as well. The branch without a linear coefficient reduces to the previously excluded cubic. This is an ordinary mathematical proof, independent of the finite leading-coefficient computations. The original A087597 infinitude problem remains open.

## Coefficients and decimal word rules

In the strict plateau, an output index of degree four gives a difference polynomial of degree eight. With input degree six, the second-highest input exponent is \(8-6=2\), so write \(R=\pm(2P+3)=r_0+r_1X+r_2X^2+r_6X^6\), \(r_0>0\) odd, \(r_2r_6\ne0\). When \(r_1=0\), the first and seventh groups force the linear and cubic output-index coefficients to vanish. Substitution of \(Z=X^2\) then gives a cubic in \(Z\) with quadratic output index, which has already been excluded.

Suppose \(r_1\ne0\). The signed sextic construction gives \(S=b_0+b_1X-cX^2+b_3X^3+b_4X^4\), \(b_0\ge0\), \(b_1,c,b_3,b_4>0\), \(y=2b_0+1\). The zero fifth group requires \(b_1b_4=cb_3\). Below are the internal signed words \(E_i=-[X^i]R^2/8\) and their unsigned counterparts \(B_i=5[X^i]\bigl(S^2+S\bigr)\).

| \(i\) | \(E_i\) | \(B_i/5\) |
|---|---|---|
| 1 | \(-r_0r_1/4\) | \(yb_1\) |
| 2 | \(-(r_1^2+2r_0r_2)/8\) | \(b_1^2-yc\) |
| 3 | \(-r_1r_2/4\) | \(yb_3-2b_1c\) |
| 4 | \(-r_2^2/8\) | \(yb_4+2b_1b_3+c^2\) |
| 6 | \(-r_0r_6/4\) | \(b_3^2-2cb_4\) |
| 7 | \(-r_1r_6/4\) | \(2b_3b_4\) |
| 8 | \(-r_2r_6/4\) | \(b_4^2\) |

The two words have the same number of trailing decimal zeros \(t\). For a nonzero word let \(\sigma\) be the actual sign of its lowest nonzero jump. Then \(E/10^t\equiv\sigma B/10^t\bmod20\), since all differences at higher places are multiples of 20. In particular, the smaller of the two valuations at two and five transfers together with its attaining primes. Moreover \(v_2(E)=v_2(B)\) whenever \(v_2(E)\le v_5(E)+1\). At the extra boundary \(E/10^t\) has valuation one, which is preserved modulo four. For every \(h\ge0\), \(v_2(E)\ge h+1,\ v_5(E)\ge h\) imply \(2^{h+1}\mid B\). All divisibility implications also hold for zero groups. [Mod-20 proof](quintic-complete-review.md)

## Normalization and the first two-adic restrictions

The scale theorem reduces the leading coefficient to \(|r_6|=q10^J\) with \(q=2,4,8\) and \(0\le J<6\). Indeed the leading coefficient of \(P\) is \(|r_6|/2\), with the same decimal order. Set \(K=v_2(r_6)\). Then \(v_5(r_6)=J\) and \(1\le K-J\le3\).

The denominator-three coefficient filters give \(4\mid r_1,r_2,r_6\), \(5\mid r_1,r_2\) and \(5\mid r_0\) when \(J=0\). Write \(r_1=4u,r_2=4v,r_6=4w\). Signed and unsigned words have the same parity. Group eight makes \(b_4\) even, group four then makes \(c\) even, and group three makes \(b_3\) even. Groups one and two give \(u\equiv b_1\equiv v\bmod2\). Finally, group six gives \(w\equiv b_3^2\bmod2\), so \(w\) is even and \(3\le K\le8\).

If \(K=3\), \(E_6\) has \(v_2=1,\ v_5\ge1\), using \(5\mid r_0\) if \(J=0\). This forces \(v_2(B_6)=1\), impossible because \(4\mid b_3^2-2cb_4\).

From now on \(K\ge4\), hence \(J\ge1\). For \(E_8=-r_2r_6/4\), \(v_2(E_8)\ge4,\ v_5(E_8)\ge2\). The decimal rules give \(8\mid B_8\) and \(100\mid B_8\), hence \(4\mid b_4,\ 5\mid b_4\). An odd \(v=r_2/4\) would give \(v_2(E_4)=1,\ v_5(E_4)\ge2\), in conflict with \(4\mid B_4\). Thus both \(u,v\) are even, \(40\mid r_1,r_2\), and \(b_1\) is even. Now \(v_2(E_3)\ge4,\ v_5(E_3)\ge2\) imply \(8\mid B_3\). Since \(8\mid2b_1c\) and \(y\) is odd, \(8\mid b_3\).

## Excluding \(K=4,5,6,7\)

For all these phases \(v_2(E_6)=K-2\), \(v_5(E_6)\ge J\ge K-3\). The mod-20 rule therefore fixes
\[
 v_2(B_6)=K-2 .
\]
When \(K=4,5\) this is two or three, while \(16\mid b_3^2-2cb_4\) from \(8\mid b_3,\ 2\mid c,\ 4\mid b_4\).

For \(K\ge6\), \(J\ge3\) and \(40\mid r_2\), so \(v_2(E_8)\ge7,\ v_5(E_8)\ge4\). Hence \(32\mid B_8,\ 10^4\mid B_8\), which give \(8\mid b_4,\ 25\mid b_4\). Also \(v_2(E_4)\ge3,\ v_5(E_4)\ge2\), so \(8\mid B_4\). In \(B_4/5\), both \(yb_4\) and \(2b_1b_3\) are multiples of eight, forcing \(4\mid c\). Therefore \(64\mid B_6\) since \(8\mid b_3,\ 4\mid c,\ 8\mid b_4\). At \(K=6,7\) this contradicts the required two-adic valuation four or five.

## Excluding the final magnitude \(800{,}000\)

At \(K=8\) the normalized pair must be \(J=5,\ q=8\), so \(|r_6|=800{,}000\). The previous conclusions \(40\mid r_1,r_2,\ 2\mid b_1,\ 4\mid c\) still hold.

1. The eighth group has \(v_2(E_8)=v_2(r_2)+6\ge9\) and \(v_5(E_8)=v_5(r_2)+5\ge6\). The decimal rules give \(128\mid B_8\), so \(16\mid b_4\). They also give \(10^6\mid B_8\), hence \(125\mid b_4\).
2. The sixth group has \(v_2(E_6)=6,\ v_5(E_6)\ge5\), so \(v_2(B_6)=6\). Because \(128\mid2cb_4\), the equation \(B_6/5=b_3^2-2cb_4\) forces **\(v_2(b_3)=3\)**.
3. If \(v_5(r_2)=1\), then \(v_5(E_8)=6<v_2(E_8)\) transfers to \(v_5(B_8)=6\). This is impossible for \(B_8=5b_4^2\), whose five-adic valuation is odd. Consequently **\(25\mid r_2\)**.
4. It follows that \(E_3=-r_1r_2/4\) has \(v_2(E_3)\ge4,\ v_5(E_3)\ge3\). The extra factor of two after three common zero digits gives **\(16\mid B_3\)**. On the other hand \(B_3/5=yb_3-2b_1c\), where \(v_2(yb_3)=3\) and \(16\mid2b_1c\). Thus **\(v_2(B_3)=3\)**, a contradiction.

The proposed further fact \(16\mid r_2\) also follows at this stage: \(16\mid B_4\) by its displayed formula, whereas \(v_2(r_2)=3\) would give \(v_2(E_4)=3,\ v_5(E_4)\ge2\) and force \(v_2(B_4)=3\). The third-group contradiction needed only \(8\mid r_2\).

## Consequence for output degree four

For any nonconstant triangular output in this strict plateau, its value degree equals the sum of the top two input exponents. At output-index degree four, input degrees five, six and seven are the only interior choices. Degree five is ruled out by the complete quintic argument. Degree six is excluded above in both linear-term branches. Degree seven would have positive exponents seven and one, contrary to the two-exponent reduction. The degree-eight endpoint, with only the constant below the input leading term, is excluded by the smallest positive output exponent. Thus **no degree-four output index in this plateau gives a solution**, irrespective of the leading coefficient. This leaves other output degrees and construction families open. The argument used neither a finite search cutoff nor a Lean or official checker run.

| Mathematical dependency | SHA-256 |
|---|---|
| [Signed sextic shape and word equations](../pell/sextic-signed-construction.md) | 7803adcdca34c605c630413adc2d32e7aa9f6bdca6d44bb83b61207803c74ad1 |
| [Cubic exclusion](cubic-complete-review.md) | 35af9acdf2e2fb5167846b3f3d9387b528f3fd73926fa512a7c88642b3e20b7f |
| [Quintic exclusion and mod-20 transfer](quintic-complete-review.md) | 7e02aaf44e8e0d457001f365a1431d6cf487906444602e4ce06b95b694b5e9e9 |
| [Scale normalization](decimal-scale-normalization-review.md) | 3cf6730cae6e15b33a67cf850d89e01afbcd6ac6e56bad4877000106b79b6527 |
| [Degree partition](../pell/output-degree-partition.md) | 9b4aa970566f12da40b1590c1525650b6f2196b0838893671a81f00d44f0f09c |
| [Denominator-three coefficient restrictions](polynomial-coefficient-review.md) | 69f7d8fab957d6cc5497e2b55b53edc1454f30828095c3fcea71ced6c36a05ab |
