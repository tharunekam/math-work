# Private prime factors in every finite translated window

Consider the two original decimal quotients

$$
 Q_1(t)=(740\cdot10^{136+199t}+1)/2391,\qquad
 Q_2(t)=(35730\cdot10^{12460+83338t}+1)/83339.
$$

Both are integral at every nonnegative index. Given a finite list of sites (family, offset), a starting arithmetic progression of positive indices, and any finite forbidden set of primes, there is a subprogression and a different prime for each list entry. The assigned prime divides that site's term at every index of the subprogression and divides no other distinct site there. Repeating a site requests several distinct private factors for that site.

For a site with coefficient $c$ and slope $u$, its numerator has the form $c X^u+1$, with $X=10^n$. Any common divisor $m$ of two quotients also divides their numerators. For the same slope, the equalities $cX^u=dX^u=-1$ modulo $m$ give $c=d$ modulo $m$ by multiplying each equation by the other coefficient. At distinct offsets the positive coefficients are strictly increasing, so $m\leq\max(c,d)$. For different families put the odd slope $u=199$ first and the even slope $v=83338$ second. Multiply $(cX^u)^v=1$ by $d^u$ and $(dX^v)^u=-1$ by $c^v$. The left sides agree. Thus $m\mid d^u+c^v$, a fixed positive integer independent of the starting index. These arguments also bound the entire pairwise gcd, including composite common divisors.

For the finite list, adjoin to the forbidden set all integers through the finitely many pairwise bounds. The existing finite-suite theorem produces simultaneous prime divisors outside this enlarged set along one subprogression. A prime assigned to one site therefore cannot divide any distinct site. Repeated entries use the existing distinctness guarantee.

The concrete 128-offset certificate uses the same progression for both families. Its initial term has 3,194 decimal digits and its positive step has 3,196. Each of the 256 sites has four private prime factors, from 1,024 distinct primes with largest 86,069. The independent verifier checked every one of the 262,144 prime-site pairs, the exact original numerator modulo its denominator times its assigned prime, and the period congruences. Five altered certificates failed as expected. The Python verifier independently expresses the same checks using integer modular exponentiation and trial primality. Its hosted run also compiles the actual symbolic Lean statements with the pinned kernel.
