# A 56-step separation between opposite terminal splits in any small failure

In the four-generator signed Cayley graph of SL₂(Z/nZ), write T for the final population and P for the penultimate population. For any n≥4, a failure P<T with a mixed terminal sphere and T≤192 forces every pair of opposite terminal splits to have projective right distance at least **56**. Consequently, if two opposite split sets are in the same two-step component of terminal centers, that component and its endpoint rotations provide at least **192 signed positions** in the last two spheres. This implies the desired final comparison whenever T≤96 and such a component exists.

The verified small signed spectra handle the initial moduli and the even-level theorem handles every even modulus. We can assume n≥1341 is odd. The complete principal-length comparison through 58 rules out all of its registered odd moduli in a failure of this size. At principal length ≤55 the only possible mixed moduli have strictly unimodal physical spectra. At length 56 the physical n=1713 has the same property, and every other possible mixed modulus already has P≥1034. There is no odd length 57 or 58 in this range.

For a terminal split at an absolute exponent k the full signed diameter D is k+1 or k+2. Thus two opposite exponents i,j differ by at most one, and their projective displacement is T^(i+j) up to inversion. The centered exponent of this power exceeds 55. For n≤6774 this follows directly from the certified list of all split candidates. For higher n use the established bound 200k≤93n, and the signed volume bound excludes k≤28. Indeed the order exceeds n³/2 by the Euler product, whereas the signed ball at radius 30 has fewer than 4 F34 elements.

A path of length ≤55 to that translation splits into halves of lengths ≤27 and ≤28. The two integral endpoints can be oriented so their primitive bottom rows agree modulo n. If the bottom rows agree over the integers, their relative element is an integral pure translation. Its geodesic length is the absolute integral exponent, which cannot cover the centered exponent here. Otherwise at least one nonzero coordinate difference is a multiple of n. The exact integral bottom-row coordinate bounds at depths 27 and 28 are 2847 and 3927. This gives n≤6774. The verifier recomputes both bounds by the integral normal-form recursion.

The 2831-level exact Euclidean-frame packet supplies the full list of candidate split exponents at every odd modulus in this interval. Enumerate each same or adjacent pair and test its sum at length ≤55. For congruent primitive rows the signed determinant of the two top rows is the translation exponent up to central sign and inversion. Enumerating both radius-28 charts and keeping only length sums ≤55 includes every possible midpoint orientation. There are **34,100 exponent pairs on 1,775 odd moduli** before any principal-length or signed-population exclusion. The largest such modulus is 6173. These are candidates for the distance condition.

For a candidate split, the exact signed-circle sieve tests the two proposed diameters. A mixed spelling of T^k with length ≤k gives both central signs at cost ≤k and excludes the split. A signed circle point known beyond D excludes that proposed diameter. Circle terminal, penultimate and combined lower bounds can exclude a failure of size ≤192. In particular each noncentral negative terminal translation supplies four distinct left and right rotation predecessors. Both exponents in a pair must have the same remaining D.

| Circle cutoff | Undecided moduli | Undecided pairs |
|---:|---:|---:|
| 54 | 685 | 2,830 |
| 56 | 268 | 419 |
| 58 | 3 | 3 |

One explicit mixed Euclidean word finishes each remaining pair. The integer frame with first column (1+nx,nz) has the indicated mixed cost at the centered residue e or its negative. Reflection allows the other orientation. Appending pure shears then gives both signs at cost at most k for every k≥ceil((e+cost)/2) through the cyclic midpoint. The slope at n=6107 gives an equality and still provides both signs.

| n | Opposite exponents | Candidate D | z | x | e | Mixed cost | Excluded from k |
|---:|---|---|---:|---:|---:|---:|---:|
| 4999 | 68, 68 | 69 or 70 | 283 | −260 | 70 | 65 | 68 |
| 5597 | 69, 70 | 71 | 575 | 129 | 59 | 58 | 59 |
| 6107 | 61, 61 | 62 or 63 | 509 | −367 | 61 | 61 | 61 |

The arithmetic in each final row is checked by multiplying the actual Euclidean rotation-and-translation word modulo n. This exhausts the original odd-level cases. For the component consequence, let L be the total right length of a shortest two-step chain of centers between the opposite sets. The previous 38-step rotated-split separation supplies h=max(0,1+floor((73−L)/4)) protected centers from each end. The signed union has size at least 4+2ceil(3L/2)+4h. For L≥56 its minimum is 192, attained by the expression at L=56.

Run `node verify-opposite-55-small-mixed.cjs` for the recorded finite comparison and extremal arithmetic. With `--replay` it rebuilds the original projective gap census and every signed-circle record used in each of the three stages. The modulus and threshold conditions above are part of the theorem.
