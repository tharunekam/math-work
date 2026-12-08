# Complete eight-prime searches on two Lagrange–Leech tetrads and an Egense grid

J. Lagrange and J. Leech give two integral triad–tetrad examples in §8, pp. 757–758 of their 1986 paper. Each leg from the triad makes a right triangle with each leg of the tetrad. Adjoining zero to both lists gives four known rows on five columns, with a zero column forcing each row offset to be a square. The constructors' attribution and all published leg lengths are preserved in literature-seeds.json. [Original paper](https://electronicsandbooks.com/edt/manual/Magazine/M/Mathematics%20of%20Computation/1960-2002/pdf/1986_v046_n174/2008012.pdf)

After scaling the tetrad leg lengths to coprime integers, the two five-column root lists are (0,353600,117810,142025,700672) and (0,1211364,3635840,3015936,611325). The 15 four-cycle plans for each tested respectively 775,782,720 and 4,481,609,664 primitive unsigned ratios. The exact nonzero-square sieve retained 840 and 884 signed ratios. Rational reconstruction on both tables recovered the four known rows. Neither had any additional four-column row under the tested cycle conditions.

## Simultaneous prime restrictions on numerator and denominator

The two positive tetrads are mutual reciprocals with integer multiplier L=428,338,310,400. For any nonzero rational leg x and nonzero tetrad leg a,

    (L/x)² + (L/a)² = (L/(xa))² (x²+a²).

Thus x is compatible with the first tetrad exactly when L/x is compatible with the second. The three nonzero known legs map bijectively. If x=n/q is positive and reduced, the reduced denominator of L/x is n/gcd(n,L). For a genuinely new leg, both q and n/gcd(n,L) must therefore have at least nine effective prime factors. Here the number of effective primes of an odd integer m is ω(m), and for an even m it is ω(m/2). Since these two denominators are coprime, at least 18 distinct primes divide nq. This restriction is valid at any height and follows from the two separate exhaustive computations.

## Egense's five-column example

Thomas Egense also published the four row offsets (0,6557625,13395456,19008000) and the five column roots (420,2760,4520,7320,16212). Dividing the roots by 4 gives primitive columns. All 15 plans tested 10,360,272 primitive unsigned ratios and retained 992 signed square ratios. The four original rows reappear. One additional offset 13,714,747,200/3,721 meets columns indexed 0,2,3,4. No new offset meets all five columns in these cycle conditions. [Original grid](https://www.thomas-egense.dk/math/constructing_magic_squares_of_squares_from_mols.html)

For each table use the wide GMP engine and cycle_ratios.py with --seeds literature-seeds.json and --table 1, 2 or 3. The separate result files include all individual plan counts and four-column rows.
