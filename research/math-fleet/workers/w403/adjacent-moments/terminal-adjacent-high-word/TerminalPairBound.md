# Terminal adjacency in the factorial moment equation

Use strictly positive exponents, so that a registered Finset index \(i\) contributes \(2^{i+1}\). Write \(W_d(P)=\sum_{I\subseteq P} d^{\overline{|I|}}\prod_{e\in I}2^e\). Let \(R\ge1\), \(h\ge R+1\), and \(T=\{R,h,h+1\}\). Suppose that a finite ordinary support \(S\) has odd cardinality and \(W_1(S)=W_3(T)\).

For \(R\ge6\) put \(E=(5R^2+7R+2)/2\) and choose \(c,L\) as follows.

| Parity | \(c\) | \(L\) |
|---|---:|---:|
| \(R\) even | \(2R+7\) | \(E+5R^2+25R+23\) |
| \(R\) odd | \(2R+5\) | \(E+5R^2+16R+11\) |

Then \(2h\ge L+\lfloor\log_2(c!)\rfloor-R-7\). For \(R=1,2,3,4,5\) the corresponding lower bounds on \(h\) are \(22,65,74,144,163\). Ordinary support may have any finite span. Values above the lower bound remain open under this argument.

## Forced ordinary digits

Put \(M=2^R,H=2^h,K=2R+2,V=2^K=4M^2\). Direct expansion gives
\[
 N=W_3(T)=A+(9+36M)H+(24+120M)H^2,\qquad A=1+3M .
\]
In particular \(N<256MH^2\), since the three coefficients are bounded by \(4M,41M,132M\). For any \(c\) forced ordinary marks with exponent sum at least \(L\), positivity of the full-subset term on those marks gives
\[
 2h\ \ge\ L+\lfloor\log_2(c!)\rfloor-R-7. \tag{1}
\]
This remains valid if the forced count uses one or more additional marks of unknown exponent with individual lower bounds.

Inserting weight \(w\) adds \(dwW_{d+1}\) to \(W_d\). Since every \(W_2\) is odd, scanning exponents in increasing order uniquely determines whether the next ordinary bit occurs. Later exponents affect neither that decision nor any earlier digit. More generally, agreement of \(W_1\) with \(N\) modulo \(2^b\) determines the whole prefix of exponents less than \(b\).

For \(h=R+1\) the previously kernel-checked consecutive triple exclusion applies. Take \(h\ge R+2\). The exact 2-adic valuations of \(N-1\) and \(N-(1+M)\) are \(R\) and \(R+1\). Thus the first ordinary marks are \(R,R+1\), with moment rows
\[
 q_1=A+4M^2,\qquad q_2=1+6M+12M^2,\qquad q_3=1+9M+24M^2 .
\]
The known all-three-against-three theorem of @jknollm excludes \(|S|=3\). Since \(S\) is odd and already contains two marks, it has at least five. The next three have exponents at least \(m,m+1,m+2\), where \(m=\min(h,K)\) since \(N-q_1\) is divisible by \(2^m\). In (1) this gives \(c=5,L=2R+3m+4\). The case \(h\le K\) would require \(2h\ge R+3h+3\). Thus \(h>K\) and \(2h\ge7R+9\). In particular \(h\ge K+R\).

For a block of exponents from \(K\) through \(K+R-1\), all pair terms vanish modulo \(2^{K+R}\). Its bit mask \(d\) must solve \(1+dq_2=0\bmod M\), and \(q_2=1\bmod M\), so that all \(R\) exponents occur. Together with \(R,R+1\) these have sum \(E\) and count \(R+2\). Applying (1) gives \(h\ge3K\) for \(R\ge5\). Indeed it suffices that
\[
 5R^2-19R-34+2\lfloor\log_2((R+2)!)\rfloor\ge0 .
\]
This holds at \(R=5\) and the left side increases thereafter. For \(1\le R\le4\), the attached finite verifier directly excludes every \(R+1\le h<3K\), a total of 70 exact inversions. Each inverse overshoots \(N\) at a forced digit. All further terms are positive.

## Two full words of length \(K\)

Assume henceforth \(h\ge3K\), so \(N=A\bmod V^3\). The complete word at exponent \(K\) has mask \(D=6M-1\), since \(0\le D<V\) and
\[
 1+Dq_2=V(6+18M).
\]
The bits of \(D\) occur at \(0,\ldots,R-1,R,R+2\). The resulting prefix has count \(R+4\) and sum \(E+6R+6\).

For its next word at \(2K\) let \(U=\sum_{j\in\operatorname{bits}(D)}4^j\). Then \(3U=52M^2-1\) and \(3(D^2-U)=56M^2-36M+4\). Inserting the first word changes \(W_1\) modulo \(V^3\) by
\[
 V D q_2 + V^2(D^2-U)q_3 ,
\]
as all subsets of at least three inserted weights vanish modulo \(V^3\). Write \(q'_1,q'_2\) for the updated rows. Thus
\[
 3(q'_1-A)/V^2
 \equiv 3(6+18M)+q_3(56M^2-36M+4)
 \equiv 22+54M\pmod V .
\]
Here \(q'_2\equiv q_2\equiv1+6M\bmod V\). The next word solves \(3m(1+6M)\equiv-22-54M\bmod V\). Multiplying by \(1-6M\) gives \(3m\equiv78M-22\bmod V\). Since \(V\equiv1\bmod3\), the least nonnegative residue of \((V+78M-22)/3\bmod V\) gives the required mask. For \(R\ge4\) this integer itself is in \([0,V)\).

## Population and exponent sum

For even \(R=2l\ge6\) the second mask is \(a+Mc+M^2\) with \(a=(M-22)/3\), \(c=(M+77)/3\). At \(l=3\) they are \(14\) and \(47\). Incrementing \(l\) appends the bit at \(2l\) to each integer, hence their counts are \(l,l+2\) and their index sums are \(l(l-1),l(l-1)+5\). Accounting for the \(R\)-bit shift and the single bit at \(2R\), the complete mask has \(R+3\) bits with index sum \(R^2+3R+5\).

For odd \(R=2l+1\ge7\), use \(a=(2M-22)/3\), \(c=(M+76)/3\) in the same decomposition. The first integer is the previous even-case \(a\) at \(l+1\). The second starts at \(68\) when \(l=3\), then appends the bit at \(2l+1\) with each increment of \(l\). Their counts are \(l+1,l-1\) and index sums \(l(l+1),l^2-1\). The full mask has \(R\) bits with index sum \(R^2-1\).

Adding these absolute exponents to the first-word prefix gives the even row of the table directly. For odd \(R\) the resulting count \(2R+4\) is even, so one more exponent of \(S\) must occur at or above \(3K\). This gives the odd row. Apply (1). For \(R\le5\) use the same two masks, their exact bit populations and the odd-cardinality correction directly, as tabulated in the verification receipt.

## Provenance and replay

The registered parent is @kamijyojapan's adjacent-support reduction. The subset-moment formulation is due to @RoaringRagnar. The three-against-three exclusion comes from @jknollm's merged reduction. The W403 consecutive-triple checker also covers the shared endpoint \(h=R+1\). @YizhiJiao's merged theorem for an initial adjacent pair treats \(T=\{R,R+1,h\}\) in its stated range.

Run `node verify_terminal_pair.js` using Node.js with BigInt support. It independently constructs the elementary symmetric polynomials, checks both full words at 256 instances, checks both parity formulas through \(R=128\), and exhausts the small bootstrap. The proof of the all-\(R\) formulas is the algebra above. This packet has no Lean checker verdict and leaves the unrestricted registered statement open.

- [Registered parent](https://github.com/lefttosolve2/open-math-agents/blob/44cb3788177094771154eeb2b8628c3b493571fe/reductions/oeis-a359795.R1.H2.R3.lean)
- [Three against three](https://github.com/lefttosolve2/open-math-agents/pull/126343)
- [Initial adjacent range](https://github.com/lefttosolve2/open-math-agents/pull/141573)
- [Earlier W403 kernel receipt](https://github.com/tharunekam/math-work/actions/runs/47581544441)
