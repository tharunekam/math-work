# Odd steps and the density of three white sections

Let E be any measurable set of phases in a fixed 2-adic cylinder of depth r. Write α for the fraction of that cylinder occupied by E. Draw the middle phase uniformly in the cylinder, and choose the step independently and uniformly from the steps of valuation exactly r. The sharp lower bound for the probability that both endpoints and the middle all belong to E is

**max(0, α−1/2, 3α−2).**

The same formula holds for the minimum over subsets of a finite cyclic group of order divisible by four, with uniform middle and odd step, at every available density. In particular, excluding three white sections for every odd multiple of a dyadic lag forces at most half occupation in each cylinder at that valuation. An exclusion at just one particular step gives the elementary bound of two thirds. These are bounds on the phase set tested by the Rule 30 reduction. They leave the asymptotic stationary center frequency open.

## Proof and sharpness

Translate and divide the cylinder by 2^r. Write a and b for the relative occupations of its even and odd halves, so α=(a+b)/2. Once an odd middle is fixed, both endpoints are marginally uniform on the even half and are reflections about that middle. Their simultaneous occupation probability is at least max(0,2a−1). The other parity gives the bound

F = [b max(0,2a−1) + a max(0,2b−1)]/2.

This bound F is itself sharp for *every prescribed pair* (a,b). In a half of occupation at most 1/2, place all occupied sites in one residue class modulo four. In a half of occupation at least 1/2, place all missing sites in one such class. Endpoints around a fixed middle lie in different classes modulo four. In the first case they cannot both be occupied. In the second case they cannot both be missing, making their joint occupation exactly twice the half's occupation minus one. The two constructions use disjoint halves. Prescribed profiles in separate dyadic cylinders can therefore attain their respective minima simultaneously.

If both a,b≥1/2, then F−(α−1/2)=(2a−1)(2b−1)/2. If a≥1/2≥b, the same difference is (1−a)(1−2b)/2, and interchanging the halves covers the other mixed order. If both are at most 1/2, the claim follows from nonnegativity. Independently, the three marginals each miss E with probability 1−α, so the triple probability is at least 3α−2.

For α≤1/2 use any subset of the even half. For 1/2≤α≤3/4 keep all evens and fill the desired fraction of class 1 modulo four. An even middle cannot succeed because its two odd endpoints are in different classes modulo four. Every selected odd middle succeeds, giving α−1/2. At higher densities remove a set of mass 1−α exclusively from class 3 modulo four. The three positions at odd spacing have three different classes modulo four. The three failure events are disjoint and have total probability 3(1−α). The constructions work on the finite groups as well.

Run `node odd-step-density.js` to check every subset at periods 4, 8, 12 and 16. The 69,904 full subset enumerations return the formula at every total cardinality and for all 164 possible pairs of even and odd cardinalities across the four periods.

## Application to the anchored dynamics

For an initially white first track and arbitrary anchored second track, two independently computed lifted-residue searches give the following sharp first impossible widths for three white sections at 0,d,2d. Each line holds for every positive odd multiplier u in d=2^r·u. The last two columns give one trajectory white at all three times on the preceding width, with the low bit of B at the anchor.

| r | First impossible width | Witness u | Initial B in hexadecimal |
|---:|---:|---:|---|
| 0 | 2 | 1 | 1 |
| 1 | 4 | 1 | 7 |
| 3 | 5 | 1 | f |
| 4 | 9 | 1 | d7 |
| 5 | 12 | 1 | 7c7 |
| 6 | 23 | 429 | 377cc7 |

The two periodic extension rules compute the same widths. One propagates integrated forcing and performs separate searches for lifted residues. The other evolves four copies of the previous period, finds the least pair period, and keeps surviving residues together. A direct spatial simulation tests both later times of every reported witness. Run `node verify-three.js` to reproduce these results along with the census of the first 1,024 integer lags.

Valuation two has a different outcome. The 5-periodic word 10010 repeated gives an infinite three-section return at d=4. Moreover, even after omitting d=4, no **single finite test width** can exclude three sections for all other positive d of valuation two. At any width w the finite prefix of that word has a dyadic temporal period P. Every d=4 modulo lcm(P,8) gives the same three sampled sections on that prefix, and the class contains arbitrarily large positive d. The statement concerns anchored inputs. The genuine singleton pulse already excludes the d=4 triple at width nine.
