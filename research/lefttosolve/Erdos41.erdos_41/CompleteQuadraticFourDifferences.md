# A complete quadratic interval of primitive four-term discrepancies

For every fixed J>0 and all sufficiently large primes p≡2 mod 3 there is an ordinary integer B₃ row of n=p+O_J(1) sites in [0,O_J(p³)] for which **every** 1≤d≤Jp² is a discrepancy a+b−c−e from four distinct sites. Apart from O_J(1) explicitly identified displacements, each d has Ω_J(p) representations on pairwise disjoint quadruples. The quadratic scale is optimal for cubic-span rows. This finite statement does not assert a uniform cubic bound on an infinite enumeration.

## All nonzero directions in a finite-field plane

Use the p points (t,t²,t³) over F_p. They satisfy B₃ by Newton's identities for p>3, and cubing is injective for p≡2 mod 3. Fix a nonzero vector (r,q,0). If r≠0 let the positive and negative parameter pairs have sums S and S−r. For each S set
```
D=rS−(r²+q)/2,   Q=r²/3+S(q−r²)/(2r),   P=Q+D.
```
Use P and Q as the respective products. Direct expansion gives the required discrepancies in the first three moments. The two monic discriminants S²−4P and (S−r)²−4Q are simultaneously nonzero squares for at least (p−5√p−16)/4 inputs. Indeed expand one quarter of the product of one plus their quadratic characters, subtracting at most four for zeros. A monic quadratic square has nonnegative character sum and otherwise the sum has absolute value ≤√p. Their monic quartic product is either a square or has character sum bounded by 3√p by the multiplicative Weil estimate. Each good input gives two internally distinct pairs. Sharing a site between them would leave an equality of cubes on the remaining sites, forcing both pairs equal by cube injectivity, contrary to the nonzero discrepancy.

If r=0 and q≠0 take both sums zero and P=Q−q/2. As Q varies the two distinct affine discriminants −4Q,−4P are simultaneously nonzero squares p/4+O(√p) times by the same character expansion. Each input again gives one distinct valid comparison. For any fixed nonzero vector a given vertex occurs in at most one positive and one negative pair: after fixing that vertex, the other three form a signed one-minus-two representation with disjoint supports, unique by B₃ after cross-addition. Hence greedily selecting a comparison rules out at most five counting itself, and there are ≥c p vertex-disjoint representations per vector, for absolute c>0 and p sufficiently large.

## Bounded independent lifts

Take an even H≥max(64,4J+4), B=3Hp. Independently and uniformly choose u_t,v_t,w_t in {0,…,H−1}, and set
```
U=[t³]_p+p u_t,  V=[t²]_p+p v_t,  W=[t]_p+p w_t,
X(t)=B²U+BV+W.
```
The least representatives are used. Every digit is below Hp, so equality of three sums decodes all digit sums. Reduction to the field gives B₃. The leading U are distinct modulo p, hence every native positive site difference exceeds B²−(B+1)Hp.

For each required d choose its centered radix decomposition d=Bq+r with |r|≤B/2. Then 0≤q<p for large p. If (r,q) is nonzero modulo p, take its disjoint family from the plane argument and request exact integer digit differences ΔU=0, ΔV=q, ΔW=r. In each coordinate the bare integer discrepancy has magnitude <2p. Thus the required change in the four lift indices is an integer of magnitude ≤3H/2+2≤2(H−1). Every integer in that range is attainable as a difference of two two-term sums of indices. Each fixed comparison therefore succeeds with probability at least H^(−12), independently across its disjoint family. A binomial lower-tail estimate leaves Ω_H(p) successes except with probability exp(−c_H p). A union bound over at most Jp² targets proves simultaneous existence.

For fixed J this step can be made deterministic in polynomial time. Enumerate a disjoint family for each d and let X_d be its number of successful comparisons. Set τ to the integer part of one fourth of the common lower bound for the expected family success count. The initial expectation of Σ_d 2^(τ−X_d) is <1 for sufficiently large p by disjointness and 1−z≤exp(−z). After partially fixing indices, every factor in E[2^(−X_d)] remains the product of 1−Pr(success)/2 over that family. Each individual probability is a rational finite enumeration over at most twelve choices of independent indices. Set each index to a value minimizing the rational conditional expectation. The conditional average shows it never increases. Enumeration, rational bit lengths and the total running time are polynomial in p for fixed H. At the end every target has more than τ surviving witnesses.

The only zero-vector cases have q=0 and d=r a multiple of p. They therefore lie among p,2p,…,Kp with K=3H/2.

## A fixed-size repair

Use fixed radix R≥10, C=10R^(K+2) and j=0,…,K. Put T at a sufficiently large fixed multiple of 1+max_t X(t)+Kp, and adjoin the two sites
```
T(C+R^j)+jp,        T(C−R^j).
```
Their matched sums 2TC+jp repair all missing multiples with four distinct endpoints.

In any triple equality the coarse coefficients C±R^j must agree in sum, as the native sites and jp remainders contribute total difference of magnitude <T. The dominant C fixes the number of gadget sites, and base R recovers the signed multiplicity at every j (difference coefficients have magnitude ≤6). After cancelling common gadget sites, a nontrivial comparison must exchange one opposite pair of one index against one opposite pair of another index. There is space for at most one other summand per side. If it is native the required native difference has magnitude at most Kp, excluded by the native site gap. If it is another gadget the common term cancels. With no native comparison the nonzero difference in the jp remainders excludes equality. The full union is B₃ and still has cubic diameter with a constant depending only on J.

Any B₃ extension of this row has no site difference in [1,Jp²]: cross-adding such a site pair to its disjoint two-pair witness gives equal sums of distinct triple multisets. Conversely an n-site set of diameter N has a site gap ≤N/(n−1). This proves optimality in order of magnitude at critical span and gives a matching necessary quadratic scale loss when grafting a donor with consecutive sites. This latter comparison concerns the cubic-span subclass of seeds.

The exact native validator checks the formula for 66,240 nonzero vector displacements over 15 primes. As an independent integer example, the bare p=1607 moment row gives 1,290,421 proper native pairs and a minimum site gap of 15,847,608. Only 25 displacements through 38,736 need repair; using those actual remainders in the same fixed-size construction yields an explicit 1,659-site example.

For the character-sum input see L. Babai, *Weil’s character sum estimate*, Theorem 4.3, https://people.cs.uchicago.edu/~laci/HANDOUTS/weil.pdf .
