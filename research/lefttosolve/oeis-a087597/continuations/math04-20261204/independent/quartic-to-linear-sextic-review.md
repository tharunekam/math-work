# Review of a sextic extension with a linear lower part

For each specified quartic upper path, the proposed nonzero-linear extension has finitely many choices even when the new terminal and the decimal exponent are unrestricted. The four fixed-terminal runs exclude all such extensions of the 24,537 supplied upper profiles using the 60 listed terminals with both signs of their centered input root. A separate unrestricted-terminal run excludes all such extensions of the first 135 profiles. I derived the scale and terminal bounds, replayed the four fixed-terminal receipts, and checked the full smaller-profile scan using a freshly compiled terminal enumerator. These conclusions concern this form of extension.

## Digit words and integral coefficients

Take \(R'=A_0+A_1X+KX^2R\), \(Y'=V_0+V_1X+KX^2Y\), with \(Y=2S+1\), \(V_0>0\) odd and \(K=10^b\). The first signed group is \(-A_0A_1/4\); its integrality and odd \(A_0\) imply \(4\mid A_1\). The second is \(-(A_1^2+2A_0Kr_0)/8\), now forcing \(4\mid Kr_0\). Since \(r_0\) is odd, \(b\ge2\). The leading coefficient \(Kr_4\) is consequently divisible by five. The previously proved internal coefficient restrictions make \((R')^2\) constant modulo five, including its leading term. Thus \(5\mid A_1\), giving the required \(20\mid A_1\). A nonzero \(A_1\) has nonzero first word, so its unsigned value \(5V_0V_1/2\) forces \(V_1>0\). An integral output index requires \(V_1\) even. The \(A_1=0\) branch has \(V_1=0\) and is covered separately by the constant extension.

The largest new cross-term degrees are seven on the input and six on the output. Groups 8 through 10 therefore copy old groups 4 through 6, scaled by \(K^2\). Decimal scaling only inserts zero jumps below their digits. The prescribed upper path and the old entering digit \(d_3\) remain valid. Its leading-digit equation is preserved by the same decimal scale. In group 7 write \(e\) for every signed reading of the old unsigned \(B_3\) ending at \(d_3\), allowing all ten possible entering digits. Direct multiplication gives
\[
 K^2e=K^2E_3-KA_1r_4/4,\qquad U=A_1/K=4(E_3-e)/r_4.
\]
Primitive \(r_4\) has no prime factors outside two and five. Hence choosing the least \(K_0=10^{b_0}\) with \(b_0\ge2\) and \(U_0=K_0U\in20\mathbb Z\) terminates. For \(U\ne0\) every permitted scale is \(K=tK_0\), \(t=10^z\), \(z\ge0\). The procedure checks all signs of \(U\).

## Recovering the scale at a given terminal

Given \(A_0,V_0\) and terminal exit digit \(d_0\), decode \(-A_0U_0/4\) to get \(F_1>0\). Scaling the signed word by \(t\) scales its unsigned value likewise, so \(5V_0V_1=2tF_1\). In particular the part of odd \(V_0\) coprime to ten divides \(F_1\). For group 5, expansion gives \(E'_5=t^2K_0(K_0E_1-U_0r_2/4)\) and \(B'_5=K^2B_1+5K(V_0s_3+V_1s_2)\). For each entering digit let \(F^*\) be the unsigned reading of the integer in parentheses. With \(L=F^*-K_0B_1\), these identities yield
\[
 tL=5(V_0s_3+V_1s_2),\qquad
 t(V_0L-2s_2F_1)=5V_0^2s_3 .
\]
Thus \(L>0\), and a nonpositive denominator in the second equation gives no positive scale. A positive denominator determines at most one rational \(t\). The executable measures the group-5 word in units larger by \(K_0\), so its stored difference is \(K_0L\); multiplying both sides of the scale equation by \(K_0\) gives exactly its integer trial. The filters for a positive integral power of ten and even integral \(V_1\) are necessary. Identical \(U\) or \(L\) need only be tried once per profile and relevant terminal since the candidate polynomials depend on these values. The test recomputes all groups from the actual terminal and checks the final upper digit and the index congruence \(3\mid R'(1)\).

## A terminal bound independent of the trial list

The oddness of \(V_0\) and the second scale equation give \(0\le z\le v_2(s_3)\). Moreover \(5V_0V_1=2tF_1\) implies \(2^{z+1}\mid V_1\). For integral \(W=10^zL/5\) one needs positive \(V_0,V_1\) satisfying \(W=s_3V_0+s_2V_1\). On putting \(V_1=2^{z+1}w\), the least positive congruence solution for \(w\) maximizes \(V_0\). The original code uses the first positive multiple of the reduced modulus when the representative is zero. This enforces both positivity and the requirement \(V_0\equiv1\bmod2\). Maximizing over all upper inversions, group-5 words and eligible \(z\) gives a rigorous upper bound, even if the maximizing pair fails other necessary conditions. Since \(A_0^2=9-8a_0-8E'_0\le9+8B'_0=10V_0^2-1\), the new centered input terminal is bounded as well.

I independently inverted \(B_3\) digit by digit from its upper endpoint. To compute each cap I wrote \(V_0=1+2j\) and solved the complementary congruence \(2s_3j\equiv W-s_3\bmod 2^{z+1}s_2\), taking the largest allowed nonnegative \(j\) subject to \(W-s_3V_0\ge2^{z+1}s_2\). This recovered the same 430 positive bounds across 28 of the first 135 profiles, with \(V_0\le242{,}922{,}499\) and \(\lvert A_0\rvert\le768{,}188{,}391\). The supplied C++ executable accepts bounds only through 900,000,000; the derived bound falls within that range. The mathematical finiteness argument allows larger derived bounds for other profile sets.

## Exact replays and scope

The fixed-terminal replays on old \(\lvert r_1\rvert\) in 1–200, 201–1,000, 1,001–3,000 and 3,001–6,000 matched their full archived JSON. The old profiles originate at the previously audited positive odd counter. They retain its old coefficient, boundary and terminal filters even though the new terminal may differ. Across the four intervals there were 47,305 nonzero high ratios and 360,481 profile/terminal occurrences through the coprime-part filter with a positive difference. Two scales reached the exact check. Independent convolution and integer digit decoding reproduced both group-2 failures.

| Centered constants \((A_0,V_0)\) | First failing group | Unsigned value from input | Required output value |
|---|---:|---:|---:|
| \((31,15)\) | 2 | 50,012,350 | 27,087,500 |
| \((1,1)\) | 2 | 12,041,985 | 1,183,250 |

For the first 135 old profiles, I compiled the terminal scanner afresh and replayed the complete unrestricted-terminal computation. All 384,094,196 positive odd magnitudes through the inclusive bound were scanned. Of 67 terminal rows, 66 satisfied the \(V_0\) bound. Both signs of \(A_0\) were tested. Every field of the JSON, including the retained terminal list, the 53 high ratios, 438 integrality occurrences and the empty hit list, matched. Recompiling with the exact relative-source command in the scanner receipt also matched its binary digest. At the derived cap the scanner's signed 64-bit intermediates fit: \(r^2<6\cdot10^{17}\), and \(B_0\le19\lvert E'_0\rvert<1.5\cdot10^{18}\) bounds the unsigned word and the subsequent discriminant. Floating square-root estimates are corrected by integer comparisons.

These results give no global exclusion for degree-six inputs with second-highest exponent four. The registered A087597 infinitude question remains open. No Lean or official checker ran in this review.

| Reviewed item | SHA-256 |
|---|---|
| [Linear extension proof](../fresh-positive/quartic-to-linear-sextic.md) | 172930cb8268d6039691ecd4e56e1b3939b217593d17fb87348a427b9281ded9 |
| [Fixed-terminal extension](../fresh-positive/quartic_to_linear_sextic.py) | 2f0f1577b53934487c83786ed721eba847f87f9c3a50e479fcf98cc6b09cc598 |
| [Unrestricted-terminal bound and search](../fresh-positive/linear_sextic_terminal_bound.py) | 7c42c214c9116514264f5b2493de5f146c2b9fcdd4975a5b192f460620fb8fbe |
| [1–200](../fresh-positive/quartic-to-linear-sextic-001-200.json) | 47dff509c5e022290b9ab84263d1bf3a07a08911c2b88c09d672f6504caed560 |
| [201–1,000](../fresh-positive/quartic-to-linear-sextic-201-1000.json) | 075b2d549a9f439cb4e5355ef2b9cf0bba392a8757a9addf92b600c9aaff89a2 |
| [1,001–3,000](../fresh-positive/quartic-to-linear-sextic-1001-3000.json) | a0232a743cca6c4b837957a817db35de2c07ba2e6f385fe606673cdcbfec0b69 |
| [3,001–6,000](../fresh-positive/quartic-to-linear-sextic-3001-6000.json) | cac6e482c2a5d0f100c2d8b316203752c904347969a2e150c7fae2d2e2e96aec |
| [Two exact group-2 mismatches](../fresh-positive/quartic-to-linear-sextic-exact-scales.json) | ea042afa8a7370860a0dbf37049d6dc5425a71eada026742f1723386726543d2 |
| [All-terminal receipt](../fresh-positive/linear-sextic-all-terminal-001-200.json) | e68d282068800e1854cda84341096461d82e1f1a7dd1646ab83954b6a4912737 |
| [Scanner replay receipt](../fresh-positive/linear-sextic-terminal-scanner-replay.json) | ac974735e6c17755c9663f47747b8fc1533d6ee3ee7ae8a0369d009e63737b65 |
