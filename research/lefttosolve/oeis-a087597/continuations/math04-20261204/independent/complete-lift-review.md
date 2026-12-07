# Independent review of the two-step odd-width lift

There is a common width threshold beyond which **every** triangular integer of odd width, lifted twice by the stated rule with either sign at either step, has nontriangular adjacent difference at the second lift. No hypothesis about earlier triangular outputs is needed. I checked the proof from the integer word at the second lift through the real square-root estimate. It covers every congruence branch because its conclusion excludes an integer square root outright.

## Uniformity in the starting input

Let the original width be \(2j+1\), set \(u=10^j\), and take the positive original centered root \(z\). The input is less than \(10u^2\), so \(z^2<80u^2+1\) and \(z\le9u\). With \(q_0=10u^2\), the next centered root is \((2q_0^2+4q_0)/3\pm z\), positive for large \(u\). Its triangular input divided by \(q_0^4\) tends uniformly to \(1/18\), strictly between \(10^{-2}\) and \(10^{-1}\). Thus the new width is \(4(2j+1)-1\), again odd. Write it \(2k+1\), so that \(t=10^k=10u^4\), \(q=10t^2\), and \(h=u^2\). At this second step the old centered root has the exact form \(x=(20/3)t+(40/3)h\pm z\). These formulas give absolute bounds independent of the initial terminal, the previous output and the signs.

In the high expansion the leading transition from fives to sevens has weight \(q^3/10\) and digit two. The next cuts have respective weights \(q^2t\) and \(q^2h\). At the first, the repeated seven changes to eight or six, giving a unit difference. At the second, the plus sign changes the end of the eights to \(891\) followed by ones, giving \(10+8=18\) times the weight. The minus sign changes the end of the sixes to \(664\) followed by fours, giving twice the weight. The discarded input perturbation is \(O(q^2(u+1))\), uniformly. A cut between that scale and \(q^2h\) has fractional part \(1/9\) or \(4/9\), so the lower perturbation preserves its integer prefix. This verifies use of the earlier high expansion for arbitrary starting inputs. With \(V=q^2/100\), the exact split \(D=q^3/5+q^2A+L\), \(0\le L<V\), gives \(100A\in\mathbb Z\) and \(A=t+C_sh+o(h)\), uniformly for \(C_+=18,C_-=2\).

## The two decimal cuts below the high part

Let \(H/q^2=(q+2)^2/18+sx/6\) and let the remaining input perturbation be \(T=sxq/3+m\). The first summand of \(H/q^2\) is integral because \(6\mid q+2\). As \(x\) is odd, the possible nonzero residues of \(sx\) modulo six are 1, 3, 5. The corresponding fractions \(1/6\) and \(5/6\) have tails of sixes and threes after their first digit. At \(1/2\), \(m<q\) and \(x\to\infty\) give \(\operatorname{sgn}T=s\), uniformly. Use the zero tail for \(s=+1\) and the nine tail for \(s=-1\). In the latter case the expression at a lower power of ten is an integer one less than the ordinary floor, plus a fractional part of one. This represents the same rational number and records the digits approached from below. The edge from the first fractional digit to the second has weight \(V\). Taking \(L=D\bmod V\) therefore omits that edge and retains the digits below it.

At \(W=qt\), the repeating background digit is \(g\); every digit between \(W\) and \(V\) beyond the exceptional top is also \(g\). The ratio \(W/V=10/t\) tends to zero. Here \(T=s(20/9)W+O(qh+q)\), and the old fractional part in the chosen representation is \(g/9\). The following pairs give the new digit at \(W\) and the new repeating fractional digit, both equal to \(g+2s\).

| Sign | Possible old digits \(g\) | Corresponding new digits \(g+2s\) |
|---|---|---|
| \(+1\) | \(0,3,6\) | \(2,5,8\) |
| \(-1\) | \(3,6,9\) | \(1,4,7\) |

Indeed \(g/9+s20/9=2s+(g+2s)/9\). The digit \(g+2s\) lies inside the digit range in all six cases, so there is no carry or borrow into \(10W\). This includes the old nine tail, for which \(1-20/9=-2+7/9\) relative to the lowered integer part. The single surviving edge below \(V\) and down to the next cut is at \(W\), with difference two.

Choose \(U=q10^{\lfloor3k/4\rfloor}\). Then \(qh+q=o(U)\) and \(U=o(W)\). At \(U\) the retained expression, including the leading perturbation, has fractional part \((g+2s)/9\), at least \(1/9\) from either integer endpoint. Thus the smaller residual cannot change the digit at \(U\) or any higher digit. It can affect edges only below \(U\), with total value less than \(U\). This proves \(L=2qt+o(qt)\) uniformly, including at both one-sided half-integer boundaries.

## Distance from an integer square root

For \(Y=\sqrt{8D+1}\), the squared expression divided by \(1600t^6\) is
\[
 1+\frac{A}{2t^2}+\frac{1}{10t^3}+o(t^{-3}).
\]
Since \(A/t\to1\), the cubic Taylor polynomial for the square root has error \(O(t^{-1})\) after multiplication by \(40t^3\). The low perturbation contributes \(2+o(1)\); its products with \(A/(2t^2)\) are \(o(1)\) on that scale. The remaining terms are \(40t^3+10tA-5A^2/(4t)+5A^3/(16t^3)\). Now \(A^3/t^3\to1\) and \((A-t)^2/t\to C_s^2/10\), since \(h^2=t/10\). Putting \(n=100A\in\mathbb Z\) gives
\[
 80Y=3200t^3+8tn-2n+100t+185-10C_s^2+o(1).
\]
The explicit integer on the right is odd in both signs. For large enough initial width the error has magnitude less than one, which is impossible if \(Y\) is an integer. All bounds above are uniform in \(z\le 9u\) and the finite sets of signs and repeating digits. This is one width threshold for the two-step rule. The proof gives no numerical value for it. It imposes no congruence on a preceding output root, including at the primes two and five, and makes no assertion about an isolated lift from an arbitrary terminal or about other operations.

## Integer replay

Running the frozen checker with Python exited zero with empty standard error. Its 22,471-byte standard output matched the recorded JSON byte for byte. I also independently computed \(D\) by successive integer division by ten; computed the new input directly from the rational polynomial for the lift; and evaluated the displayed lattice center with exact rational arithmetic and an integer square root. All fields of all 72 recorded comparisons agreed, including the early failures.

| Current width | Comparisons | Strict lattice inequalities passed | Actual square outputs |
|---:|---:|---:|---:|
| 3 | 12 | 0 | 0 |
| 11 | 12 | 1 | 0 |
| 43 | 12 | 12 | 0 |
| 171 | 12 | 12 | 0 |
| 683 | 12 | 12 | 0 |
| 2,731 | 12 | 12 | 0 |

All six possible sign and background-digit pairs occurred at each of the four largest sampled widths. The samples use three starting indices and four fixed or alternating sign patterns. They supply examples of the asymptotic separation and do not certify a universal finite cutoff. The infinitude of A087597 remains open. No Lean or official checker ran in this review.

| Reviewed source | SHA-256 |
|---|---|
| [Two-step obstruction](../variable-width-mixed/complete-lift-obstruction.md) | 54672416115f9e6216b41b5bcdc5757dee7fe64a00b6eb11cceaf8a3f93bcd1c |
| [Underlying variable-width map](../fresh-positive/variable-width-lift.md) | ef6549ac76533e6aec53136dba995c8d6ef8ec35904da1c22bdf6e06e92e1fb4 |
| [Earlier high-cut derivation](variable-width-review.md) | 2b339a6287f57d4fcf23e0fd60525c838d0794cd2aea73e93f26aed765a8f564 |
| [Exact comparison program](../variable-width-mixed/check_lattice.py) | 9e88bd158b6549065fd1201377652c3dcc77aa084030866c81a2c11818b24547 |
| [Recorded positive and negative comparisons](../variable-width-mixed/check-lattice-results.json) | 1a5cfc019db7e6e9601e16634aa6d9dc361699615477fe991ab13dfae298d88c |
