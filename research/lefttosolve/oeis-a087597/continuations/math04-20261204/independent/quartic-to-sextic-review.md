# Review of the quartic-to-sextic extension

The proposed constant-term extension admits a finite exact test for each specified quartic upper path. The implementation tests all permitted decimal scales, including both signs of the new input constant. The 24,537 input profile occurrences from the four earlier quartic batches gave zero extensions satisfying the new terminal equation. This covers the specified construction from those profiles. Degree-six inputs with second-highest exponent four in general remain open.

## Which paths and scales are covered

Let \(R=r_0+r_1X+r_2X^2+r_4X^4\), \(Y=2S+1=y_0+2s_1X+2s_2X^2+2s_3X^3\). The old groups at 3 through 6 must realize the signed and unsigned words from the chosen entering digit \(d_2\) through the top digit \(h\). The old group at the units and the old groups 1 and 2 may fail. The recorded input set also inherits the old bounds and parity filters used before the quartic driver's positive odd terminal counter. For example it retains \(r_0^2\le10y_0^2-1\) and a bound on \(s_1\) in terms of \(\lvert r_1\rvert\). These restrictions affect which *old* paths were supplied. There is no assertion that a partial upper match outside those filters must satisfy them.

For the proposed \(\widehat R=A+KX^2R\), \(\widehat Y=V+KX^2Y\), take \(K=10^b\), \(b\ge0\). A genuine triangular output requires odd \(V\); its unsigned group 2 is \(5VKy_0/2\), so \(V\) is positive. The centered input constant \(A\) is odd of either sign. Its signed group 2 is \(-AKr_0/4\). Since \(A,r_0\) are both odd, integrality forces \(4\mid K\), or \(b\ge2\). All the higher nonconstant coefficients of \(\widehat R\) are then multiples of four. Thus \(-[X^i]\widehat R^2/8\) is integral for each \(i>0\). The coefficients of \((\widehat Y-1)/2\) are also integral.

Squaring gives the old squares multiplied by \(K^2X^4\), together with the cross terms \(2AKX^2R\) and \(2VKX^2Y\). At indices 7 through 10 the cross terms vanish. Scaling an unsigned word by \(K^2\) inserts \(2b\) zero transitions at its low end and leaves its upper digits unchanged. The signed word scales by the same factor. The upper path starts at \(d_2\) and ends at \(h\) as before. In fact, for given signed and unsigned values the signs of all nonzero digits are unique. If two sign assignments differed, their difference divided by two would have highest nonzero digit term of magnitude at least \(10^n\) while the total lower magnitude is at most \(10^n-1\). With the final digit specified, those signs determine the entering digit. Thus retaining the old \(d_2\) imposes the actual inherited boundary. The leading square changes its scale by \(10^{2b}\) and keeps the unique nonzero leading digit \(h\).

## The two groups that fix the repair

At group 5 the old input coefficient at degree three is absent. Its signed value is simply \(K^2E_1\), while its unsigned value must be \(K^2B_1+5VKs_3\). For each of the ten possible entering digits, decoding \(E_1=-r_0r_1/4\) gives the unsigned value \(F\) and its exit digit; decoding the scaled word preserves that exit. Thus \(K(F-B_1)=5Vs_3\). The sign assumptions force \(\Delta=F-B_1>0\). Exact two-adic valuations give \(b=v_2(s_3)-v_2(\Delta)\). There is at most one \(b\) per entering digit. Checking the threshold \(b\ge2\) and the divisibility by \(5s_3\) retains every positive odd \(V\), at all initial exponents.

At group 6 the output cross term vanishes, and the signed input cross term is \(-AKr_4/4\). Every path for \(B_2=5(s_1^2+y_0s_2)\) from the exit of group 5 to \(d_2\) gives a signed value \(e\). Its scaled path gives the equation \(K^2e=K^2E_2-AKr_4/4\), hence \(A=4K(E_2-e)/r_4\). Signed division with zero remainder checks all possible integral odd \(A\), including negative values. The terminal then has signed value \(c-a_0\), \(c=(9-A^2)/8\), and must give unsigned value \(5(V^2-1)/4\). This is a multiple of ten for every odd \(V\). Its units digit therefore forces the single choice \(a_0=c\bmod10\).

The published implementation would recheck the terminal followed by all groups 1 through 10 and the upper digit. Group 11 is absent because the two highest input exponents are six and four. Group 12 is the prescribed leading square. The final divisibility by three is equivalent to \(3\mid P(1)\) for \(P=(\operatorname{sgn}(r_4)\widehat R-3)/2\), since all coefficients of this numerator are even before division by two. The positive leading sign gives a nonnegative eventual input index. In the recorded run, every candidate failed at the terminal before these final checks.

## Replay and profile correspondence

I replayed the frozen program on the inclusive range \(1\le\lvert r_1\rvert\le6000\). It exited zero with empty standard error and reproduced the entire 952-byte JSON. All five embedded source hashes matched the executable sources.

I separately instrumented the previously reviewed quartic driver in memory to record \((R,S,d_2,h)\) exactly when it increments the positive odd terminal counter. The two multisets matched exactly, and all 24,537 tuples with these boundary digits were distinct. A second extension calculation used integer digit decoding and recursive unsigned-word inversion. For each \(\Delta>0\) it tried every \(b\) from two through \(v_2(s_3)\), a complete range since \(v_2(\Delta)\ge0\). It tested the divisibility and oddness of \(V\) directly, with no reliance on the main code's formula for the unique exponent.

| Checked stage | Occurrences |
|---|---:|
| Old positive odd upper profiles, counting multiplicity | 24,537 |
| Positive odd \(V\) after group 5 | 34,100 |
| Signed odd \(A\) after group 6 | 170 |
| Terminal equalities | 0 |
| Full identities | 0 |

These last two candidate counts retain path multiplicities; a value of \(V\) or \(A\) may occur more than once. The computation does not test a variable linear repair, an independently scaled output, or an arbitrary sextic with this support. The registered infinitude problem remains open. No Lean or official checker ran in this review.

| Reviewed source | SHA-256 |
|---|---|
| [Extension equations and scope](../fresh-positive/quartic-to-sextic.md) | ca8fcbdf36228cc92841bde17fe66e71820a9f69a2382fcc3cbfd686b7252509 |
| [Extension program](../fresh-positive/quartic_to_sextic.py) | 74cc66a180ecbe4fa996b09bc78ac5ba834c3621fac95e5e3f993bd92913d5d8 |
| [Exact result](../fresh-positive/quartic-to-sextic-results.json) | f79e707b5267d3baa793e02199ee12699b8cd07bf01a85b719889a19512e5a32 |
| [Original quartic driver](../fresh-positive/quartic_linear_reconstruct.py) | 2636352fed770efb4a4805aceaf2752f80af0d86fb8521560de207ec898e5112 |
| [Original quartic range review](quartic-linear-review.md) | cccb1b437b9c6762cc2f29358273172b9e234d0801de39a53fa606ab1ec6c1cb |
