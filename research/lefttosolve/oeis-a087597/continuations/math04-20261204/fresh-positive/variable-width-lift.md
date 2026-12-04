# A square leading term under an odd-width triangular lift

Write \(D\) for the absolute adjacent digit differences and \(x^2=8m+1\). Start with an odd-width triangular \(m\), put \(w=2k+1\), \(t=10^k\), \(q=10^w=10t^2\), and choose \(s\in\{-1,1\}\). The proposed operation is
\[
 x'=\frac{2q^2+4q}{3}+s x,\qquad m'=\frac{x'^2-1}{8}.
\]
Its coefficients depend on the current decimal width. Holding the old \(x\) fixed and varying \(t\) would instead give the denominator-three polynomial index with numerator \(100t^4+20t^2+(3sx-3)/2\). The fixed-seed polynomial test does not decide iteration because the next old centered root is \(x'\).

## Elementary exact identities and leading estimate

The integer \((2q+4)/3\) is divisible by four, since \(q\equiv1\pmod3\) and \(q\) is even. Thus \(x'\equiv sx\bmod4q\), the centered root is odd, and
\[
 m'\equiv m\pmod q,\qquad D(m')\equiv D(m)\pmod{q/10}.
\]
The second congruence retains exactly the internal differences of the old suffix. The input expansion is
\[
 m' = \frac{q^4+4q^3+4q^2}{18}
     +s\frac{xq^2}{6}+s\frac{xq}{3}+m.
\]
Because \(x\le\sqrt{8q+1}\), the input has width \(4w-1\) for all sufficiently large \(w\), uniformly in both signs. The next scale therefore satisfies \(t'=10t^4\). The decimal expansion of the two highest monomials is \(q^4/18+2q^3/9\). At the \(q^3\) cut, the first term's fractional contribution is \(5/9\) because \(q\equiv10\pmod{18}\). Adding \(2/9\) changes the repeated five to repeated seven without an integer carry. This transition contributes exactly \(2q^3/10\) to \(D(m')\) for all sufficiently large \(w\). All other edges lie at places of size \(O(q^2(1+x))\). To see this bound, cut at any decimal place \(V\) exceeding ten times the magnitude of the discarded tail. The fractional part of the unperturbed number at \(V\) is \(7/9\) throughout the relevant plateau, hence the perturbation does not change the integer above that cut. The remaining difference word is smaller than \(10V\). In particular
\[
 D(m')=q^3/5+O(q^2(1+x)),\qquad 8q^3/5=(40t^3)^2.
\]
The leading term being square is only a necessary first part of the construction.

## An asymptotic argument for independent review

The following argument concerns any putative unbounded iteration using either sign at each step. It has been numerically checked on the tower of **inputs**, before imposing triangular output; it has not received independent proof review. In particular the digit expansion below is not a separate infinitude claim.

At an interior stage write \(t=10u^4\) with \(u\) the previous scale. The input recurrence gives
\[
 x=\frac{20}{3}t+\frac{40}{3}u^2+O(u),\qquad h=u^2=\sqrt{t/10}.
\]
The \(O(u)\) term is the signed preceding centered root. At the \(q^2t\) cut the existing plateau has digit seven. Adding \(sxq^2/6\) there first adds the limiting amount \(s10/9\) to the fractional part \(7/9\). For plus, the word across this cut is a run of sevens followed by eights. For minus, it is a run of sevens followed by sixes. In both cases the change contributes \(q^2t\).

At the next cut \(q^2 h\) the correction contributes the limiting amount \(s20/9\). For plus, \(8/9+20/9=3+1/9\). The carry turns a final `888` into `891` followed by repeating ones. The two nonzero differences contribute \(18q^2h\). For minus, \(6/9-20/9=-2+4/9\). The borrow turns `666` into `664` followed by repeating fours. This gives \(2q^2h\). The residual perturbation is \(O(q^2u+q^2)\), hence \(o(q^2h)\). As in the leading estimate, the displayed nonterminating fractional plateau stays away from the bounding integers at cuts between this perturbation and the retained cluster. Thus, writing \(C_+=18,C_-=2\), the proposed expansion is
\[
 D(m')=q^3/5+q^2t+C_s q^2h+o(q^2h).
\]
If the new output is triangular, its positive centered root must consequently satisfy
\[
 y'=40t^3+10t^2+10C_s t h+o(th).
\]
This follows by subtracting \((40t^3+10t^2)^2\) and dividing by the sum of roots; the extra term \(100t^4\) in that square is \(o(t^4 h)\).

For an old triangular output, \(y=\sqrt{8D(m)+1}=O(t)\). A branch with \(y'\equiv\pm y\pmod{t^2}\) would have \((y'-40t^3\mp y)/t^2\) an integer tending to ten, hence eventually equal to ten. That is incompatible with the third term of size \(t h\). The actual suffix congruence only implies \(y'^2\equiv y^2\pmod{8t^2}\). It does **not** imply either single signed congruence modulo \(t^2\). In particular mixed choices of signs at two and five and singular roots at five remain outside this argument. No invariant closing those branches has been proved.

## Exact checks at the available seeds

The [seed provenance](pinned-w07-seeds/retrieval.json) identifies the three frozen W07 lists. Their union consists of 124 distinct numbers. The [test](repdigit_lift.py) recomputes both triangularities before using a seed, checks both signs at all 70 odd-width sources, and tests the entire new discriminant by integer square root. Its only successful directed move is \(6\to666\) at the minus sign. Both outgoing moves from 666 fail. The two local earlier transfer-output lists add no sources outside those 124. Thus the tested seeds do not start an infinite orbit of this move. The [full result](repdigit-lift-results.json) has no claim about seeds outside that finite union, and there is no Lean check or root proof.
