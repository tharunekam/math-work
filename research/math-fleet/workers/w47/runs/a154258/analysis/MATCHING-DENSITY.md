# Disjoint Fibonacci indices in logarithmically many prime representations

Fix a positive modulus M and a class r. Suppose that for some s₀,t₀ ≥ 2, at least one of F(s₀), F(t₀) is odd, and r−F(s₀)−F(t₀)² is coprime to M. There are positive constants c and δ, depending only on this choice, such that for every sufficiently large real X at least δX integers n in [X,2X] in the class r modulo M have at least c log X representations

    n = pᵢ + F(sᵢ) + F(tᵢ)²

with odd primes pᵢ, all sᵢ and tᵢ ≥ 2, and at least one of F(sᵢ), F(tᵢ) odd for every i. The primes are pairwise distinct. The ordinary Fibonacci indices are pairwise distinct, and the squared Fibonacci indices are pairwise distinct. One can also require the two index sets to be disjoint. Consequently the set of such integers with at least c′ log n representations has positive lower density relative to the fixed progression. Since both indices in any representation of an n ≤ 2X are O(log X), the order of the matching size is optimal.

This is a paper deduction. The earlier positive-density conclusion for distinct prime summands uses Lee's one-coordinate second moment. We establish the corresponding moment in both directions and use a matching.

## A mean bound along the Fibonacci sequence

For h ≥ 1 put W(h) = ∏_{q|h, q prime}(1+1/q). It is monotone under divisibility and satisfies W(ab) ≤ W(a)W(b). We claim ∑_{j≤J} W(F(j)) ≪ J, summing over j≥1.

Let z(d) denote the least positive index with d dividing F(z(d)), with z(1)=1. Periodicity of Fibonacci pairs modulo d gives existence. The identity gcd(F(a),F(b))=F(gcd(a,b)) and the divisibility F(a)|F(ab) give d|F(j) exactly when z(d)|j. Set P_R=∏_{1≤j≤R}F(j). Each squarefree d of rank ≤R divides P_R, so the sum of its reciprocal over all these d is at most W(P_R). Because log P_R ≪ R², the product of 1+1/q over prime factors q>R² of P_R is bounded by an absolute constant for R≥2. Indeed their count is at most log P_R/log 2 and each contributes at most 1/R² to the logarithm. The product over q≤R² is O(log R) by Mertens' product estimate. Thus W(P_R) ≪ log(2R). Partitioning the ranks into dyadic intervals gives

    ∑_{d squarefree} 1/(d z(d)) ≪ ∑_{k≥0} 2^(−k) (k+1) < ∞.

Expanding W(F(j)) as the sum of reciprocal squarefree divisors, and counting multiples of z(d) through J, proves the claim. Every argument above is independent of the residue class.

## A rectangular family with distinct shifts

Let L be a positive Fibonacci-pair period modulo lcm(M,2), multiplied by 12. Let S use s≥2 in the class s₀ modulo L with F(s) ≤ X^(1/4). Let T use t≥2 in the class t₀ modulo L with X^(1/2) ≤ F(t)² ≤ X^(3/4). Each set has order log X, with constants depending on L, by exponential Fibonacci growth. To make S and T disjoint with a numerical gap, restrict further to F(s) ≤ X^(1/5). This still gives order log X choices and then F(t) ≥ X^(1/4)>F(s).

All s,t preserve the witnessing residues and parity. The shift bands [F(t)²+1,F(t)²+X^(1/5)] for different t are disjoint for large X. Indeed F(t+1) ≥ 3F(t)/2 for t≥2, and F(t)²≥X^(1/2). Within each band F(s) is strictly increasing. Every (s,t) in this rectangle therefore has a distinct shift.

Use all primes X≤p≤3X/2 in the fixed reduced residue class r−F(s₀)−F(t₀)² modulo M. Their number is ≫_M X/log X by the prime number theorem for arithmetic progressions with fixed modulus. For large X all are odd and each resulting n is in [X,2X]. Write G_n for the simple bipartite graph on S and T containing an edge (s,t) exactly when the required prime p=n−F(s)−F(t)² belongs to that interval and residue class. Its edge count E_n satisfies

    ∑_n E_n = |S| |T| #{chosen primes} ≫_{M,r} X log X.

At fixed n all edges have different p by the shift separation.

## The two vertex-degree estimates

For an integer h with 0<h≤2X and h even, the classical upper-bound Brun sieve bounds the number of prime pairs of difference h in [2,2X] by C X W(h)/(log X)², uniformly in h. The familiar product involving (q−1)/(q−2) for q>2 is bounded by a constant multiple of W(h), since the quotient of the prime factors is 1+O(q^(−2)). This is the estimate used in Ballot and Luca, proof of Lemma 17, page 44. Here all differences are even because the indices in each set have the same class modulo 3.

For fixed t, the sum over n of its squared degree counts ordered pairs of edges sharing t. The diagonal s=v contributes O(|S| X/log X)=O(X). For s>v its prime difference has magnitude F(s)−F(v)>0. Let a=(s+v)/2 and b=(s−v)/2. Since s≡v modulo 4, b is even. The Fibonacci–Lucas addition formula gives F(s)−F(v)=F(b)L(a), where L(a) denotes the Lucas number. The identity F(2a)=F(a)L(a) gives

    W(F(s)−F(v)) ≤ W(F(b)) W(F(s+v)).

The map (s,v) ↦ (b,s+v) is injective. Its coordinates are positive and at most C log X. The mean bound in the preceding section now bounds the total of these pair weights by O((log X)²). Applying the prime-pair sieve bounds the off-diagonal contribution by O(X). This is uniform in t.

For fixed s, the analogous off-diagonal difference for t>u is F(t)²−F(u)² = F(t+u)F(t−u), since t≡u modulo 2. One verification uses 5F(j)²=L(2j)−2(−1)^j and 5F(a)F(b)=L(a+b)−(−1)^b L(a−b) with a=t+u and b=t−u. The map (t,u) ↦ (t+u,t−u) is also injective, so the same argument bounds the total weights by O((log X)²), the prime-pair count by O(X), and the diagonal by O(X). Summing the two estimates over the O(log X) vertices yields

    ∑_n ∑_{v in S ⊔ T} deg_n(v)² ≪ X log X.

## The matching

Take any maximal matching in each finite G_n, and let m_n be its size. The 2m_n matching endpoints meet every edge. Hence E_n ≤ ∑_{matched endpoints v} deg_n(v). Finite Cauchy–Schwarz over all (n,matched endpoint) pairs yields

    (∑_n E_n)² ≤ (2∑_n m_n) (∑_n ∑_v deg_n(v)²).

The first moment and the two degree estimates give ∑_n m_n ≫_{M,r} X log X. Each m_n is O(log X) since it is at most |S|. There are at most 2X candidate integers. It follows that at least δX of them have m_n ≥ c log X for constants c,δ>0, as claimed. Applying the estimate on [Y/2,Y] proves the lower-density statement through Y, after adjusting c.

The estimate allows an exceptional set. It supplies no pointwise prime for an arbitrary n, and it does not settle the conjecture.

## References

* Christian Ballot and Florian Luca, “On the sumset of the primes and a linear recurrence,” Acta Arithmetica 161 (2013), 33–46. The uniform prime-pair sieve estimate appears in the proof of Lemma 17. https://doi.org/10.4064/aa161-1-3
* K. S. Enoch Lee, “On the sum of a prime and a Fibonacci number,” International Journal of Number Theory 6 (2010), 1669–1676. https://arxiv.org/abs/1011.0173
* Zhi-Wei Sun, “Mixed sums of primes and other terms,” especially the stronger pointwise question in Remark 3.2. https://arxiv.org/abs/0901.3075
