# Finiteness of centered squares with long periodic ends

In the [four-return-word construction](centered-word-construction.md) every word supplies \(8m+1=121K\) and \(8D(m)+1=9K\). This note proves a global finiteness result for those words whose two ends repeat fixed patterns. In particular, for **any two fixed nonempty return patterns** \(U,V\), only finitely many words \(U^nV^j\) have integer-square \(K\), even when the two repetition counts vary independently.

Write the four return blocks in **ordinary decimal order**, reversing the strings displayed in the construction. A return pattern means any nonempty concatenation of these blocks. Let \(|W|\) be the decimal length of the internal return-word portion \(W\); the constant head and tail are excluded from this length.

**Theorem.** Fix two return patterns \(U,V\) and \(\epsilon>0\). Only finitely many distinct words
\[
         W=U^n C V^j,\qquad n,j\ge0,
         \qquad n|U|+j|V|\ge (1/2+\epsilon)|W|
\]
have integer-square \(K\). The middle \(C\) is an arbitrary, independently chosen concatenation of return blocks, possibly empty. The displayed factorization counts disjoint end segments. The result also holds with either repetition length zero; the other end must then supply the required length. The two-pattern conclusion in the first paragraph follows by taking \(C\) empty and, for instance, \(\epsilon=1/4\).

## Two limits from opposite ends of the word

For a finite nonempty decimal word \(V\), let \([V]\) be its integer value with its length retained, and put
\[
 r_V=\frac{[V]}{10^{|V|}-1}.
\]
This is the real decimal \(0.\overline V\). From the construction, the constant high prefix is \(H=47236265\), the low suffix has length 27 and value \(D_0=310487532638098225014045961\), and \(T=10^{27}\). If the internal word has length \(l\), its high prefix including the head has integer value \(v=10^lH+[W]\). Then
\[
           K=\frac{8Tv+8D_0+1}{121},\qquad
           K\equiv1\pmod8,\quad K\equiv4\pmod5 .
\]
The empty internal word can be omitted since it is a single case.

For every return pattern \(V\) the rational number
\[
                  \beta_V=\frac{8D_0+1-8T r_V}{121}
\]
is **negative**. Indeed \((D_0+1/8)/T\) has decimal expansion
\[
              0.310487532638098225014045961125000\ldots .
\]
Each of the four ordinary-order return blocks exceeds this fractional expansion before its own digits end, regardless of the digits following the block. The first two begin with \(310487946\), exceeding the initial \(310487532\). The third begins with the 27 digits of \(D_0\), followed by \(2\), exceeding the next digit \(1\). The fourth begins with \(3104875326380982250149\), exceeding the corresponding prefix ending in zero. The periodic expansion for any composite pattern starts with one of these four blocks. This proves the strict sign.

Let \(a=n|U|\), \(b=j|V|\), \(g=10^{\lfloor l/2\rfloor}\), and fix the parity \(s=l\bmod2\). If \(K=t^2\) take the positive root. It satisfies \(t\asymp g\) and \(\gcd(t,10)=1\). At the real place put
\[
          \alpha=\sqrt{\frac{8T10^s}{121}(H+r_U)}>0.
\]
The finite decimal \([W]/10^l\) and \(r_U\) have the same first \(a\) digits when \(a>0\), so their difference is at most \(10^{-a}\); the bound also holds trivially at \(a=0\). In \(K/g^2\), the other error is \(O(10^{-l})\). Dividing the difference of the squares by \(t/g+\alpha\) gives
\[
                     |t-\alpha g|\ll g10^{-a}.
\]

At the primes 2 and 5, appending \(j\) copies of \(V\) to the integer prefix \(v_0\) gives exactly
\[
             K-\beta_V=\frac{8T}{121}10^b(v_0+r_V).
\]
The denominator of \(r_V\) is prime to ten. With \(|p|_p=1/p\),
\[
  |K-\beta_V|_2\,|K-\beta_V|_5\ll10^{-b},
  \qquad |K-\beta_V|_p\ll |10^b|_p\quad(p=2,5).
\]
The formula for \(\beta_V\) gives \(\beta_V\equiv1\bmod8\) and \(\beta_V\equiv4\bmod5\) in the respective local rings, so it has two unit square roots at each place. Choose the sign \(\gamma_p\) for which \(|t-\gamma_p|_p\) is smaller. At five at least one of \(t\pm\gamma_5\) is a unit; at two the smaller valuation of \(t\pm\gamma_2\) is exactly one. Consequently
\[
               |t-\gamma_2|_2\,|t-\gamma_5|_5\ll10^{-b}.
\]
Each \(\gamma_p\) is algebraic over \(\mathbb Q\). There are only four sign pairs, allowing them to be fixed on a subsequence.

## Finiteness for unrestricted middle blocks

Use the three-place Subspace Theorem in its rational-field form. For a primitive integer vector in dimension \(d\), take \(d\) independent linear forms with algebraic coefficients at each of \(\infty,2,5\). A product of their local absolute values bounded by a fixed constant times \(\|\mathbf x\|^{-\delta}\), for some \(\delta>0\), puts the vectors in finitely many proper rational linear subspaces. [Schlickewei, *The quantitative subspace theorem for number fields*](https://www.numdam.org/item/CM_1992__82_3_245_0/) · [Rational-field statement, Evertse, Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf)

Assume there are infinitely many distinct square words. Their lengths are unbounded, and one may fix the parity and local signs along an infinite subsequence. Use the primitive vector \((t,g,1)\). The forms at infinity evaluate to \(t-\alpha g,g,1\), and those at each finite place to \(t-\gamma_p,g,1\). Each triple is linearly independent. Since \(|g|_2|g|_5=1/g\), the product over all places is
\[
              \ll g^2 10^{-a}\,10^{-b}/g
               = g\,10^{-a-b}
               \le 10^{-\epsilon l}.
\]
The height is comparable to \(g\), so the theorem applies. In particular if the trailing overlap \(b\) is unbounded, pass to a subsequence on which it tends to infinity. A single proper rational subspace contains infinitely many of the corresponding vectors; hence \(A t+B g+C'=0\) on that subsequence. Necessarily \(A\ne0\), since \(g\to\infty\). Write \(t=cg+d\) with fixed rationals \(c,d\). In \(\mathbb Q_2\), one has \(g\to0\) and \(t^2=K\to\beta_V\). Therefore \(d^2=\beta_V\) in \(\mathbb Q_2\). Both sides are rational, so this would also be an equality in \(\mathbb Q\), impossible because \(\beta_V<0\).

It remains to rule out an infinite subsequence with bounded trailing overlap. Here \(a\ge(1/2+\epsilon)l-O(1)\). Apply the same theorem in dimension two to \((t,g)\), primitive because \(t\) is prime to ten. Use \(t-\alpha g,g\) at infinity and the two coordinate forms at both finite places. Their total product is \(\ll g10^{-a}\ll10^{-\epsilon l}\). A single rational line would contain infinitely many primitive pairs of unbounded height, which is impossible. This covers even a purely leading repetition and completes the proof.

For any fixed finite menu of end patterns the same finiteness conclusion follows by finite union. The theorem gives no last exceptional word and no conclusion at the exact half-length threshold. The universal modular compatibility from the original construction still holds on the whole four-block language. The global square question for words with no sufficiently long repetitions of fixed patterns at their ends remains open.
