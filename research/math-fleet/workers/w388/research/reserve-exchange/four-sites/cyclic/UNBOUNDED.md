# An unbounded family of four-site cyclic obstructions

For arbitrarily large interval lengths H there is an assignment of one residue at each prime through a cutoff X=O(H) with the following properties. Four reserve primes each have size comparable to H. Removing them leaves four anchor sites. Removing the donor row at 5 as well leaves exactly four additional sites. Each of the four additional sites has exactly four available prime–anchor pairs, and their option matchings are edge-disjoint. No reassignment of the four reserves covers the interval once the donor is removed.

The 551-site example is the finite model. The construction below is a written analytic deduction from the finite-complexity prime-pattern theorem. It makes no claim that these covers attain the global maximum Y(X).

## Force the four cyclic permutations

Let s,t be integers in [T,1.01T] and write P=37+840s, Q=53+840t, A=3P and B=Q. The reserve labels in order will be the following four affine forms:
```
q₀=P,       q₁=(3P−Q)/2=29+1260s−420t,
q₂=Q,       q₃=(3P+Q)/4=41+630s+210t.
```
Their coefficient vectors are pairwise nonproportional. In the Green–Tao complexity criterion one may put each of the other three forms in a singleton class, so the complexity is at most two. At 2,3,5,7 the coefficients vanish and the four constants are all nonzero modulo the given prime. At every larger prime each form eliminates at most one line in the two-dimensional residue space; four lines cannot cover it. For all but finitely many primes the four directions are distinct and the normalized local factor is 1+O(1/p²), so the product is positive. Each form is positive and comparable to T throughout the specified square.

Green and Tao's finite-complexity theorem, unconditional in complexity two, now gives ≫T²/(log T)^4 parameters for which all four labels are prime. Their affine forms have fixed coefficients. In the standard von Mangoldt-weighted count, the contribution of square or higher prime-power values for one form is O(T^(3/2) (log T)^O(1)) by counting linear fibers. [Ben Green and Terence Tao, *Linear equations in primes*, Annals of Mathematics 171 (2010), 1753–1850](https://arxiv.org/abs/math/0606088).

Define a=A−2B, b=2A+B, u=−A−2B and v=−2A+B. Work first on the eight sites S=(a,b,−a,−b), U=(u,v,−u,−v). In row r one has S_i≡U_(i+r mod 4) modulo q_r, by the four elementary identities in the finite construction. The cases p∣A and p∣B give the identity and its negative, while p∣A−B and p∣A+B give the two quarter-turns.

Exclude coincidences among the eight sites, among the reserve primes, and congruences between two distinct anchors at any reserve prime. The equalities between sites or primes are affine linear. A congruence between two anchors has the form U_i−U_j=kq_r, with k restricted to an absolute finite set since the sites are O(T) and the labels are ≫T. Each excluded equation is nonidentical: at s=t=0 the eight sites and the four primes are distinct and the anchor residues are distinct at every reserve prime in the 551-site computation. Hence these equations cost O(T) parameter pairs in the box, negligible compared with the prime-pattern count. Take any remaining pair and translate all eight sites into the shortest containing integer interval. Its length H is comparable to T, as b=6P+Q is bounded below by a fixed multiple of T and both b and −b occur. All q_r>√H for sufficiently large T.

The donor at 5 contains every S site and none of U because A≡2B mod 5 and B is a unit mod 5. Before translation, all eight sites have the same residues mod 2,3,7 as the finite base tuple. At each of those primes they miss at least one class. At any p≥11 cardinality alone guarantees a missing class. Translation preserves this property. The only exceptional small prime can be 5, whose prescribed row was already set aside.

## Complete the entire interval

At every prime p≤H other than the donor and reserves, choose a residue missing S∪U. For p≤√H, with p≠5, even an arbitrary such choice leaves O(H/log H) survivors in the full interval after those rows are counted. This is the uniform large-sieve bound of Montgomery and Vaughan, Corollary 1; omitting p=5 restricts the lower denominator sum to squarefree d≤√H coprime to 5, still ≫log H. See [*The large sieve*, Mathematika 20 (1973), 119–134](https://doi.org/10.1112/S0025579300004708). The previously reserved four large primes, being >√H, do not affect this estimate.

Use a different prime in (H,CH] for each surviving site outside S∪U, after excluding the four reserved primes. Choose the absolute constant C sufficiently large: the prime number theorem supplies more than the required O(H/log H) primes in this band. Every chosen prime exceeds the width, so the class of the requested site misses all eight protected sites. Assign any remaining prime through CH, apart from the designated rows, a missing class of the eight. The fixed rows now leave exactly S∪U. Restore the donor and one reserve for each anchor to get a full cover. If the donor is removed, the four reserves must cover the four anchors bijectively and the modular sum from the finite example again precludes covering all four remaining sites.

This proves arithmetic realizability at unbounded H and reserve scale comparable to H. The obstruction is the residue realization of the classical order-four cyclic Latin square without a transversal; the prime-pattern and sieve theorems are the analytic inputs for unbounded scale.

## Positive-density constructions with reserve factors above the square root

For any fixed 1/2<γ<exp(−2/3), a positive proportion of the parameter pairs in the same box give the obstruction with each q_r>H^γ. This version uses elementary prime reciprocal sums in the parameter selection. Its conclusion is weaker than comparability to H for the four primes, but it produces positive parameter density.

Keep A=3(37+840s), B=53+840t and consider L=(A,A−B,B,A+B). These positive linear forms have size comparable to T. Select a fixed constant D such that the geometric interval length is ≤DT throughout the box. Call a form successful if it has a prime divisor > (DT)^γ. For all large T at most one such divisor can occur in a given value.

In any fixed residue class modulo a fixed integer and any fixed macroscopic interval of positive values in [aT,bT], the fraction of integers having such a divisor is log(1/γ)+o(1). Indeed one sums the counts of multiples along the progression. Each large prime is coprime to the progression modulus, the individual rounding error is O(1), and there are O(T/log T) primes to check. The reciprocal-prime sum from (DT)^γ through a fixed multiple of T tends to log(1/γ). One may extend the upper summation endpoint to the entire fixed multiple even in a short macroscopic subinterval, since its effect on the reciprocal sum is o(1).
 
The resulting failure events for any two different forms have limiting joint probability e², where e=1−log(1/γ). The two linear parts are independent. In their joint coordinates the parameter grid is a fixed-index affine sublattice, expressible as finitely many residue-class pairs modulo a fixed modulus. Approximate its macroscopic parallelogram by a fixed rectangular mesh. On each interior rectangle and each grid class the one-dimensional proportions multiply, since the two coordinates vary independently there. The outer meshed error tends to zero as the mesh is refined after T→∞. This proves the asserted pairwise probabilities without a four-variable independence assumption.

If K is the number of failed forms, then for K=0,…,4 the pointwise inequality
```
1[K=0] ≥ 1−K + (1/2)·binom(K,2)
```
follows by substitution. The limiting lower density of simultaneous successes is at least 1−4e+3e²=(1−e)(1−3e)>0. For each success use its unique large prime divisor as the corresponding q_r.

It remains to exclude undesired joint divisibilities for these variable primes. The six possible anchor differences up to sign come from the four forms A−3B, A+2B, 3A+B, 2A−B, with harmless factors 2 and possible repeats. No one is proportional to any member of L. No two members of L are proportional either. For each pair of relevant independent forms at a prime beyond all coefficient determinants, simultaneous vanishing defines only one pair of residues for (s,t). All bad parameters from primes q>(DT)^γ are therefore bounded by
```
O(Σ_{(DT)^γ<q≪T}(T/q+1)²) = o(T²).
```
Ordinary coordinate equalities also cost O(T). We may exclude all these choices without consuming the positive lower density. The preceding construction of the full fixed phase vector then applies, since q_r>H^γ>√H. This gives genuine full-cutoff arithmetic obstructions throughout an unbounded sequence of scales.
