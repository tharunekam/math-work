# Exclusion of every quintic plateau with second-highest exponent three

Consider the denominator-three plateau with integral output index \(S=s_0+s_1X+s_2X^2+s_3X^3+s_4X^4\), \(s_4>0\), \(s_0\ge0\), and centered input numerator \(R=r_0+r_1X+r_2X^2+r_3X^3+r_5X^5\), with \(r_0>0\) odd and \(r_3r_5\ne0\). Vanishing interior coefficients are permitted. In the [group identities](quintic-construction.md), \(B_i=5[X^i](S^2+S)\) is the unsigned word of \(E_i=-[X^i]R^2/8\) at \(1\le i\le8\).

For any nonzero group put \(t=\min(v_2(E_i),v_5(E_i))\). Removing its trailing zeroes gives \(E_i/10^t\equiv\pm B_i/10^t\pmod {20}\): choose the sign matching the units digit, then every discrepancy at a higher digit is twice a digit times a multiple of ten. Along with the least-valuation rule at 2 and 5 this shows that \(v_2(B_i)=v_2(E_i)\) whenever \(v_2(E_i)\le v_5(E_i)+1\). Also, for \(h\ge0\), the conditions \(v_2(E_i)\ge h+1\) and \(v_5(E_i)\ge h\) imply \(2^{h+1}\mid B_i\). The latter statement includes a zero group, whose unsigned word also vanishes.

The [decimal-scale normalization theorem](decimal-scale-normalization.md) reduces \(|r_5|\) to \(2,4,8\) times \(10^J\) with \(0\le J<5\). Write \(K=v_2(r_5)\), so \(J=v_5(r_5)\) and \(1\le K-J\le3\). The coefficient reductions from the [finite construction](quintic-construction.md) give \(8\mid r_5,r_3\), \(20\mid r_1,r_2,r_3\), \(2\mid s_2,s_3,s_4\), and \(r_1/4\equiv r_2/4\equiv s_1\pmod2\). In particular \(3\le K\le7\).

If \(K=3\), the group \(E_5=-(r_5r_0+r_2r_3)/4\) has \(v_2(E_5)=1\) and \(v_5(E_5)\ge1\), using \(5\mid r_0\) when \(5\nmid r_5\). This contradicts \(4\mid B_5=10(s_4s_1+s_3s_2)\).

For \(K\ge4\) we have \(J\ge1\). The word \(E_8=-r_3r_5/4\) has \(v_2(E_8)\ge5\), \(v_5(E_8)\ge2\), so \(8\mid B_8=5s_4^2\) and \(4\mid s_4\). The same two trailing zeros imply \(5\mid s_4\). If \(r_2/4\) were odd then \(E_4=-(r_2^2+2r_1r_3)/8\) would have 2-adic valuation one and 5-adic valuation at least two, contradicting \(4\mid B_4=5(s_2^2+2s_1s_3+(2s_0+1)s_4)\). Hence \(40\mid r_1,r_2\) and \(s_1\) is even. Now \(100\mid E_4,E_6\), where \(E_6=-(r_3^2+2r_5r_1)/8\). From \(B_6=5(s_3^2+2s_4s_2)\) we first get \(5\mid s_3\), then \(B_4\) gives \(5\mid s_2\).

* If \(K=4\), then \(v_2(E_5)=2\) and \(v_5(E_5)\ge1\), forcing \(v_2(B_5)=2\). Its displayed formula instead gives \(8\mid B_5\).
* If \(K=5\), then \(J\ge2\). Thus \(v_2(E_5)=3\) and \(v_5(E_5)\ge2\), so \(v_2(B_5)=3\). Since \(8\mid s_4s_1\), both \(s_2\) and \(s_3\) have 2-adic valuation one. Hence \(v_2(B_6)=2\). But \(v_2(E_6)\ge3\), \(v_5(E_6)\ge2\) imply \(8\mid B_6\).

It remains to consider \(K=6,7\). Put \(k=v_2(r_3)\ge3\), \(j=v_5(r_3)\ge1\), \(G=v_2(s_4)\), \(H=v_5(s_4)\). We have \(J\ge3\), so \(v_2(E_8)\ge7\) and \(v_5(E_8)\ge4\). It follows that \(32\mid B_8\) and \(10^4\mid B_8\), giving \(G\ge3\), \(H\ge2\). If \(j=1\) then \(v_5(E_6)=2<v_2(E_6)\), contradicting \(125\mid B_6\). Thus \(j\ge2\). The bounds \(v_2(E_4)\ge3\), \(v_5(E_4)\ge2\) imply \(8\mid B_4\). As \(8\mid s_4\) and \(8\mid 2s_1s_3\), we get \(4\mid s_2\).

If \(k=3\), then \(E_3=-(r_0r_3+r_1r_2)/4\) has \(v_2=1\le v_5\). From \(B_3=5((2s_0+1)s_3+2s_1s_2)\) it follows that \(v_2(s_3)=1\); whence \(v_2(B_6)=2\). But \(v_2(E_6)=3\le v_5(E_6)+1\), a contradiction. If \(k=4\), then \(v_2(E_3)=2\le v_5(E_3)\), giving \(v_2(s_3)=2\) and \(v_2(B_6)=4\). This time \(v_2(E_6)=5\) and \(v_5(E_6)\ge4\), contrary to the same mod-20 rule.

Consequently \(k\ge5\). Then \(v_2(E_6)\ge7\), \(v_5(E_6)\ge4\), so \(32\mid B_6\). Since \(32\mid2s_4s_2\), we obtain \(8\mid s_3\). For \(K=6\) the word \(E_5\) has \(v_2=4\) and \(v_5\ge3\), forcing \(v_2(B_5)=4\). But both \(s_4s_1\) and \(s_3s_2\) are divisible by 16, contradicting this equality.

Finally \(K=7\) forces \(J=4\). Since \(j\ge2\), \(E_8\) has \(v_2\ge7\) and \(v_5\ge6\), so \(G\ge4\), \(H\ge3\). From \(625\mid E_6,B_6\) and \(125\mid2s_4s_2\) we get \(25\mid s_3\). Thus \(625\mid B_5\). Here \(v_2(E_5)=5\) and \(v_5(E_5)\ge3\); the latter valuation cannot equal three as that would give \(v_5(B_5)=3\). Now \(v_5(E_5)\ge4\) forces \(v_2(B_5)=5\). Yet \(32\mid s_4s_1\) and \(32\mid s_3s_2\), giving \(64\mid B_5\). This is the final contradiction.

Thus the full quintic shape with second-highest degree three is impossible at all leading coefficients and terminals. The proof uses the coordinator's mod-20 refinement and its first two valuation cases, plus the jointly reviewed polynomial coefficient filters and scale normalization. It gives no conclusion for general input words or the registered infinitude conjecture. No solver result, finite search cutoff, or Lean run is used in this argument.
