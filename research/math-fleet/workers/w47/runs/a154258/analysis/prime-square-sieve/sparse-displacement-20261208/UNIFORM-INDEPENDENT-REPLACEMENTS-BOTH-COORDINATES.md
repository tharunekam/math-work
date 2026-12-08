# Arbitrary independent replacements in either coordinate

The uniform theorem for a bounded nonzero change of the squared Fibonacci index at a033f900402ac2b05a4b0e76991d7146da11980c holds also when it is the **ordinary** Fibonacci index that makes the prescribed bounded nonzero change. More precisely, fix a≠0, K≥1 and a lookup modulus M. For prime roots m∈(X,2X] and i,j≤c log X, allow an arbitrary integer C=C(X,j,m mod M,i mod M). Except on o((π(2X)−π(X))(log X)²) triples, every positive residual
```
m² − C − (F_(i+a)−F_i)
```
has at least K distinct proper prime divisors below m and any prescribed L(m)→∞. The exceptional estimate is uniform over all such arrays C. Taking C=F_g²−F_j² allows an arbitrary squared replacement index g(X,j,m mod M,i mod M). Together the two results treat arbitrary independent choices in either coordinate whenever the other makes a bounded nonzero change.

## Choosing split primes with independent periods

Put α₀=(1+√5)/2, β₀=(1−√5)/2, h₀=α₀^a, and c₀=(h₀−1)/(α₀−β₀), a nonzero algebraic number. Let E be the normal closure of the field containing α₀, β₀, a square root of α₀ and a square root of c₀. The construction works also for any fixed finite menu of nonzero a by adjoining all the indicated square roots. The field may have complex places.

There exists f such that E∩Q^cyc is contained in Q(ζ_f): the intersection is a number field and each member of a finite generating set lies in a finite cyclotomic field. Fix U divisible by 6M and f. We select finite groups of auxiliary primes inductively, with U dividing q−1, gcd((q−1)/U,U)=1 and with the quotients (q−1)/U pairwise coprime *between* groups. All chosen q also split completely in E.

For the induction let R be the product of the distinct primes dividing any earlier quotient. It is coprime to U and odd. Put V=U·rad(U)·R. By CRT, choose a unit class u modulo V satisfying u≡1+U mod U·rad(U) and u≡−1 mod R. The associated cyclotomic automorphism fixes Q(ζ_f) and agrees with the identity of E on E∩Q(ζ_V). It therefore extends jointly with the identity of E to an automorphism of E Q(ζ_V). The Chebotarev density theorem gives a positive-density class of primes with the required restrictions: conjugates have the same cyclotomic restriction because that extension is abelian, and the identity restriction to the normal field E remains the identity. The valuation condition at primes dividing U follows from (q−1)/U≡1 mod rad(U). For primes dividing R, q−1≡−2 mod those odd primes. This proves the required independence. Drop the finite ramified and denominator primes.

García's rank-of-apparition bound quoted in ALL-NEAREST-SURVIVORS-ESCAPE-TO-INFINITY.md permits us to require z(q)>100U√q while discarding a density-zero set. The remaining primes in each fixed induction stage have divergent reciprocal sum. Select a finite group of weight Σ1/(q−1) between 1 and 2 before imposing the next constraints. This construction uses the prime-rank estimate only with a fixed multiple depending on U.

## Why even the double-root translations have square values

Choose a prime of E above each completely split q. It gives roots α,β in F_q with α and c=(α^a−1)/(α−β) both nonzero squares. For e=(−1)^i, h=α^a and λ=(−1)^a, put v=−e(λh⁻¹−1)/(α−β). Exclude the finite primes at which v=0. With t=α^i,
```
t² [C+F_(i+a)−F_i] = t (c t² + C t + v).
```
On any fixed class i modulo U, t runs uniformly in a coset of H=⟨α^U⟩. Its size is at least z(q)/(2U), since z(q)=ord(−α²)≤2 ord(α). Thus |H|>50√q. Every t in this coset is a square because α itself is a square.

If cT²+CT+v has distinct roots, they are nonzero. The character-twist Weil estimate for t(c t²+C t+v), uniform in C, has absolute error at most 3√q+1 on any coset, by the same primitive-character expansion as for the quartic. If the quadratic has a double root r, then t(c t²+C t+v)=c t(t−r)². This is a nonzero square at every t in the coset other than r. In either case at least one third of all t yield a nonzero square for every sufficiently large chosen q. No restrictions on the residues of C have been used.

## Root and index counting

Fix j, i modulo U and m modulo M. The integer C is fixed under the remaining averaging. Across different groups the index periods are independent by CRT: after i is specified modulo U the remaining parts divide the mutually coprime groups of quotients (q−1)/U. Inside each group the square-residue weight is in [0,2] and has mean at least one third. The same variance bound and independent root-residue calculation as in the squared version forces K separate prime divisors except on a proportion tending to zero. For fixed test primes, the residue counts are uniform in C and j. The condition m modulo M introduces no overlap with the large test primes. Each equality of a positive residual to a particular detected q permits at most one positive root for fixed i,j and root class, hence contributes negligible mass. The bounds follow on complete logarithmic rectangles and then on the original domain as in the preceding proofs.

The two uniform results rule out any fixed finite menu of such lookup procedures simultaneously. Adaptive choices using more information about the other index or the full prime root remain possible in the original existential statement.

The split-prime selection uses the standard Chebotarev density theorem, for example Milne, *Class Field Theory*, Theorem 3.23: https://www.jmilne.org/math/CourseNotes/CFTc.pdf. The rank, character and prime-progression references are given in ALL-NEAREST-SURVIVORS-ESCAPE-TO-INFINITY.md.
