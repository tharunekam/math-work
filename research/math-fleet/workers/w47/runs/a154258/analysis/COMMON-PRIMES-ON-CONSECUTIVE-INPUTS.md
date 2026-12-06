# The maximal block of consecutive inputs with common prime witnesses

Put H={F_s+F_t² : s,t≥2, at least one Fibonacci term is odd}. Every odd prime p represents all six consecutive inputs p+2 through p+7. This is the unique block of six consecutive inputs that p represents. Its only blocks of five begin at p+2 and p+3. In particular, **five consecutive inputs never share two distinct odd prime witnesses**.

The sharp block length for sharing two or more odd primes is **four**. For arbitrarily large X, indeed for every sufficiently large X, there are X^(1−o(1)) bases y in [X,2X] such that the four consecutive original inputs y,y+1,y+2,y+3 share all of their largest c log log log X primes as witnesses. For instance 1856,1857,1858,1859 have the same two largest primes, 1847 and 1831, and each prime represents each of the four inputs. The result holds for the original eligibility condition and index lower bounds.

## Classification of runs of shifts

For x≥1000 consider [x,x+4]. Every shift there has F_s≥x/2 or F_t²≥x/2. There are at most two distinct Fibonacci values in [x/2,x+4], since F_(j+2)≥(5/2)F_j for j≥2. The interval contains at most one Fibonacci square, since F_(j+1)²≥(9/4)F_j². Both inequalities follow from F_(j+1)≥(3/2)F_j for j≥2 (the ratio at j=2 is two).

A fixed large ordinary row produces at most two distinct shifts in a length-four interval, since no three distinct positive Fibonacci squares lie in such an interval. If it contributes twice, the two square values involved are at most nine: the initial squares are 1,4,9,25 and successive square gaps thereafter exceed four. This forces its ordinary Fibonacci value into [x−9,x+4]. At most one large row can occur there, by the adjacent Fibonacci ratio bound. In total all large ordinary rows supply at most three shifts. If the possible large-square row supplies at most one shift, the entire interval cannot be covered.

Otherwise write U=F_t² for that square. Two different ordinary Fibonacci values in an interval of length four are at most thirteen, since successive gaps starting at 13 are at least eight. Consequently x−13≤U≤x+4 and [x,x+4]⊂[U−17,U+17]. Here t≥9. In this last interval the only possible shift values are U and U+F_i. To verify this, use the three identities
```math
 F_{2t-1}=F_t^2+F_{t-1}^2,\qquad
 F_{2t-2}=F_t^2-F_{t-2}^2,\qquad
 F_{2t-3}+F_{t-1}^2=F_t^2-F_{t-1}F_{t-4}.
```
The first is the Fibonacci addition formula. The second follows from F_(2t−2)=F_(t−1)(F_t+F_(t−2)) and the recurrence. For the third expand F_(2t−3)=F_(t−1)²+F_(t−2)² and use 2F_(t−2)−F_(t−1)=F_(t−4).

In a representation F_s+F_u² in this interval, u>t is impossible. For u=t it has the advertised form U+F_s. If u<t and s≥2t−1 the first identity exceeds the upper endpoint, and if u<t and s≤2t−3 the third falls below the lower endpoint. The remaining row s=2t−2 hits the interval only at u=t−2, giving U itself: both adjacent square gaps from F_(t−2)² exceed 17 at t≥9. All bounds increase thereafter. The offsets 0 and the positive Fibonacci values have no five consecutive integers, as 4 is absent and consecutive Fibonacci gaps from 5 onward exceed one. This proves large x cannot start a five-run even if eligibility is relaxed in the upper bound.

For 0≤x<1000 directly enumerate the eligible Fibonacci shifts through 1003. The only starting points for five consecutive shifts are 2 and 3. The exact eligible pairs for shifts 2 through 7 are (2,2),(3,2),(4,2),(2,3),(5,2),(4,3). This proves the global five- and six-run classification. For a common odd prime p just subtract p from every input. A five-run would require p to be n−2 or n−3 at start n, and these two integers cannot both be odd. Thus two distinct common odd primes are impossible.

## Four consecutive inputs sharing a growing number of largest primes

Apply the [square-offset prime-cluster construction](GROWING-PRIME-CLUSTERS.md) with even center y, squared indices t≡2 modulo three and t≥5. The consecutive-prime sieve produces X exp(−C(log log X)^5) or more centers with at least c log log log X largest primes p=y−F_t² and a following prime-free interval extending beyond y+3. For each such p, the three shifts at y+1,y+2,y+3 use the ordinary summands 1,2,3 and the same odd F_t in the squared summand. For y itself use the identity F_t²=F_(2t−2)+F_(t−2)². Both new indices exceed one, and the ordinary index 2t−2 is two modulo three, so its Fibonacci value is odd. All four target integers have the very same largest primes. The proof also gives arbitrarily high four-runs of shifts starting at F_t²; for t≥9 with F_t odd their immediate neighbors fail by the displayed local classification. The six-run and four-run conclusions bear on common prime witnesses across inputs. They leave pointwise existence of some witness at every input open.

## Why checking congruences alone yields a different sharp bound

For every modulus m, eighteen consecutive residue positions, −3 through 14, are each attained by eligible shifts modulo m. Use the eighteen pairs in the replay with signed Fibonacci indices and index zero allowed temporarily. They give exact integer values from −3 through 14 by F_(−i)=(−1)^(i+1)F_i. Translate both indices independently into the positive range using any Fibonacci state period modulo lcm(2,m); eligibility and residues are preserved. Conversely, modulo 72 the period is 24 and the 46 attainable residues have longest cyclic run exactly 18, starting only at 69. Hence 18 is the exact length allowed by all finite residue tests considered individually or jointly (take their lcm). The actual positive-index maximum is six.

The [finite replay](consecutive-shift-windows.mjs) checks the bounded search, identities for the concrete four-target witnesses and the modular period. The large-index argument above is mathematical; the independent Lean development has its own checker status.
