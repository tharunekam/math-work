# The entire odd-multiple family for the first special triple

Take the Dujella–Kazalicki–Petričević triple (30464/2223, 22815/5168, 361/7956). In the authors' elliptic construction, P=(0,abc), S=(1,√((1+ab)(1+ac)(1+bc))) and Q=(2n+1)P. The three new marks are the x-coordinates of Q, Q+S and Q−S divided by abc. As n ranges over all integers, every resulting sextuple is excluded from the zero-augmented, square-rescaled additive construction of strong-sextuple.md. This includes all six assignments of the four nonshared marks, with no height limit on n or on the rational pole.

At 53 all three starting denominators and abc are units. The translated cubic has the distinct shifts 42, 41, 5, so the elliptic curve has good reduction. Addition and reduction commute. Modulo 53 one has abc=36, P=(0,36), S=(1,17) and 2P=(5,46). Starting at P and adding 2P returns to P after six steps. The successive Q are (0,36), (17,36), (7,44), (7,9), (17,17) and (0,17). The three points Q,Q±S are finite at every step and their three normalized x-coordinates are always the multiset {0,37,52}. Thus every member reduces to the same six marks as the published example, up to permutation. The finite mod-53 Lean exclusion applies to them all.

The independent orbit replay in verify_period_six.py enumerates the curve points and computes every secant or tangent slope by a finite search. It cross-checks the full period with the modular group implementation in elliptic_sextuples.py. Both signs of S give the same set of marks. period-six.json records every point and all three x-coordinates.

The other two special triples printed on page 8 of the same paper were checked separately for n=0 through 100,000 using all 40 eligible primes up to 237. For each triple, 237 values of n and 474 assignments pass those necessary local conditions. The surviving values are candidates for further testing; the common zero index can yield a degenerate sextuple. The compressed receipt contains the prime-by-prime periodic masks and all surviving assignments for each of the three triples.

[Original construction and source examples, pages 2, 3 and 8](https://web.math.pmf.unizg.hr/~duje/pdf/strongDKP.pdf).
