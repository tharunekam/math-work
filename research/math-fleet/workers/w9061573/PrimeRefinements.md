# Logarithmic density for congruence sieves refined by fresh primes

**Partial result for `Erdos25.erdos_25` · 7 December 2026.**

Let \(D\) be any set of positive integers. For each \(d\in D\) take a finite nonempty set \(T_d\) of primes greater than \(d\), with the sets \(T_d\) pairwise disjoint. For each \(p\in T_d\), choose any residue \(a_{d,p}\pmod{dp}\) divisible by \(d\). The moduli \(dp\) are distinct, since \(p\) is the largest prime divisor of \(dp\) and occurs in just one tag set. Delete \(n\ge dp\) when \(n\equiv a_{d,p}\pmod{dp}\). Denote the union of deleted positive integers by \(B\).

**Theorem.** If \(\eta_d=\prod_{p\in T_d}(1-1/p)\le\eta<1\) for every \(d\), finite subfamilies approximate \(B\) from within in upper logarithmic density. In particular, \(B\) and its complement have logarithmic densities, equal to the limits of their finite periodic densities. The parent moduli \(d\) may share arbitrary factors. A tag used at one stage may divide any later parent.

Write \(G=\widehat{\mathbb Z}=\prod_p\mathbb Z_p\) with Haar probability \(\mu\). Let \(P_d=\{z:d\mid z\}\) be the parent cylinder, and let \(U_d\subset P_d\) be the union of the full child cylinders belonging to \(d\). Put \(U=\bigcup_d U_d\), \(U_{\le J}=\bigcup_{d\le J}U_d\), and \(P_{>J}=\bigcup_{d>J}P_d\). The deleted density asserted above is \(\mu(U)\).

**Proof.** Process the parents in increasing order. Immediately before processing \(d\), reveal all prime coordinates up to \(d\) and the coordinates at every earlier tag. This determines whether \(d\mid z\). All current tags are new, so their independent coordinates retain their Haar laws. On \(P_d\), each new congruence specifies exactly one residue modulo its tag prime. The conditional probability of avoiding every child of this parent is therefore \(\eta_d\). Outside \(P_d\) it is one. Revealing a past tag that divides a later parent causes no difficulty, because the later parent is tested before revealing its own new tags.

Let \(K_N\) be the number of matching parents among the first \(N\), and \(A_N\) the event that no child of those parents hits. Conditional expectation at each stage gives \(\mathbb E[\boldsymbol 1_{A_N}\eta^{-K_N}]\le1\) by induction. On the event that infinitely many parents match and no child ever hits, this random variable tends to infinity. Fatou's lemma shows that this event has measure zero. In other words,

$$\mu\left(\bigcap_J P_{>J}\setminus U\right)=0.$$

Here and below set difference in this display is applied to the full intersection. On positive integers the trace of \(P_{>J}\) is the set of multiples of the tail of \(D\). The Davenport–Erdős theorem approximates this trace from below by finite unions of parent progressions in upper logarithmic density and identifies its logarithmic density with \(\mu(P_{>J})\). Removing a fixed clopen set preserves this identification. Indeed, perform the same removal in a finite approximant, so both the arithmetic and Haar errors are bounded by the respective approximant errors.

Let \(B_{\le J}\) be the union of the actual delayed children of parents at most \(J\). It agrees with the trace of \(U_{\le J}\) outside a finite set. Since every later child is contained in its own parent,

$$\overline{\operatorname{ld}}(B\setminus B_{\le J})\le\mu(P_{>J}\setminus U_{\le J}).$$

The sets on the right decrease to \((\bigcap_J P_{>J})\setminus U\). Their measures tend to zero by the first part of the proof. This controls every later group at once while removing every earlier group. Any finite family of retained children is contained in some finite initial segment in increasing order of the original moduli \(dp\). This establishes finite approximation in the order used in the Erdős problem. ∎

The same proof covers variable \(\eta_d\in(0,1)\) whenever, for Haar-almost every point matching infinitely many parents, \(\sum_{d\mid z} -\log\eta_d=\infty\). Use \(\boldsymbol 1_{A_N}\prod_{d\mid z,\ d\text{ among first }N}\eta_d^{-1}\), whose expectation is exactly one. An ordinary-density version holds when every tail set of parent multiples has finite approximation in upper ordinary density. General sets of multiples need only have logarithmic density.

**Example with positive ordinary survivor density and divergent parent deficits.** Take every positive even \(d\). Choose successive finite blocks of previously unused odd primes \(p>d\), stopping each block when its product \(\prod(1-1/p)\) first falls below \(1/2\). Divergence of the reciprocal prime sum ensures termination. Since \(p\ge3\), \(1/3\le\eta_d<1/2\). Take

$$q=dp,\qquad a_{d,p}=d(p-1)/2.$$

All moduli share 2. Their squarefree prime ranks are unbounded, and \(\sum_{d,p}1/(dp)=\infty\), because \(\sum_{p\in T_d}1/p\ge(2/3)\log2\) in every block. Even \(\sum_d\eta_d/d\) diverges. No finite list of rational patterns \(v a\equiv C\pmod q\), with fixed positive \(v\) and integer \(C\), covers the family. For \(d\) above all \(|C|\), any applicable pattern would have \(d\mid C\), hence \(C=0\). The tag \(p\) then divides \(v\), impossible for \(p>d>\max v\).

The survivors have **ordinary density exactly \(1/2\)**. No odd integer is deleted. For Haar-almost every even \(z\), infinitely many odd primes divide \(z\), by independence and divergence of their reciprocal sum. Each such prime \(r\) gives a matching parent \(2r\). The theorem's conditional argument therefore covers almost every even point by child cylinders. Finite child unions have periodic densities increasing to \(1/2\). The actual union is contained in the evens and contains each corresponding finite delayed union. The ordinary lower and upper densities consequently agree at \(1/2\).

**Sources and scope.** H. Davenport and P. Erdős, *On sequences of positive integers*, Acta Arithmetica 2 (1936), 147–151, [publisher and DOI](https://doi.org/10.4064/aa-2-1-147-151); [1951 elementary treatment](https://users.renyi.hu/~p_erdos/1951-07.pdf). The [Erdős 25 research survey](https://erdosproblems.ai/wiki/research/erdos_25) records other known special cases, including coherent systems, bounded prime rank, and finite rational residue patterns. Chojecki's [first-hit quotient paper](https://www.ulam.ai/research/erdos25.pdf) treats summable reciprocals and pairwise-coprime original moduli. The argument above concerns a correlated subclass of the original singleton question. Its full historical priority has not been established.
