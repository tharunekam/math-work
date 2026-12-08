# Local admissible Catalan rows characterize progression support and growing multiplicity

Generation 20 (2026-12-08 UTC). Unconditional written deduction, not independently analytically reviewed or Lean-checked. This concerns a fixed arithmetic progression and the full registered index ranges; it does not prove universal positivity or exhibit a counterexample.

Fix an even positive modulus M and a residue R mod M. For an originally odd modulus, first refine to either compatible parity. Define

    A(M,R) = { t >= 1 : there exists s >= 2 with gcd(R-F_s-C_t,M)=1 }.
    J_-(X) = #{t in A(M,R): C_t <= X^(1/4)},
    J_+(X) = #{t in A(M,R): C_t <= X}.

Let z(n) be the number of distinct odd prime summands in registered representations of n, and a(n) the full indexed count. Then there are constants c_M, eta_M, C_M > 0, uniform over the finitely many residues R for fixed M, with the following properties for all sufficiently large X.

1. If J_-(X)>0, at least eta_M of the members n of R mod M in [X/2,X] have z(n) >= c_M J_-(X).
2. The mean of a(n) over the same progression interval is at most C_M (J_+(X) + (log X)^2/X). If A(M,R) is empty, there are at most O_M((log X)^2) represented members up to X, and every witness has prime p dividing M.
3. Thus the represented members have positive lower relative natural density in the progression if and only if A(M,R) is nonempty. There is a positive relative fraction in every sufficiently high dyadic interval with a number of distinct prime summands tending to infinity if and only if A(M,R) is infinite. When A(M,R) is finite, for every threshold b(X) tending to infinity the relative fraction with a(n)>=b(X) tends to zero, even when A(M,R) is nonempty.

The second equivalence is for existence of a diverging threshold, not for every possible threshold. Neither equivalence classifies individual exceptions. In particular, emptiness of A(M,R) would give infinitely many counterexamples (by the polylogarithmic bound), but this note supplies no progression with empty A(M,R).

## Proof of lower bounds

Let P be a full Fibonacci-pair period modulo M. It exists by invertibility of the step (x,y)->(y,x+y); a positive allowed index can be found in any periodic state. For every row t counted by J=J_-(X), choose one residue class s_t modulo P such that gcd(R-F_{s_t}-C_t,M)=1. No simultaneous unit class across all rows is assumed. Use all s in this class for which X^(1/2) <= F_s <= X^(3/4). There are between c_P log X and C_P log X such indices, uniformly in the chosen residue class, for large X by Fibonacci exponential growth. Every shift h=F_s+C_t is O(X^(3/4)) and h is distinct among all chosen pairs: equal Fibonacci indices force equal Catalan indices, whereas the smallest neighboring Fibonacci gap in the selected range is at least F_s/3 >= X^(1/2)/3, greater than X^(1/4), the entire possible spread of the Catalans. This uses no global collision theorem.

For each h, the residue R-h is a unit modulo M. By the ordinary prime number theorem in fixed arithmetic progressions, uniformly over its unit classes, the number of primes p in [3X/5,7X/10] in that residue is at least c_M X/log X. Since M is even these are odd, and p+h belongs to R mod M and [X/2,X] for large X. Let Z(n) count the selected representations (with p in this interval) of n, zero elsewhere. Distinct shifts give distinct primes. The first moment is at least c'_M XJ.

Use the same Romanoff-type estimate as the earlier [positive-proportion note](../weighted-index/POSITIVE-PROPORTION.md): for h_F(v)=#{s>=2: v-F_s is an odd prime}, extended by zero for nonpositive v, Lee's Lemma 3 gives sum_{v<=X} h_F(v)^2 << X. For completeness the bound also follows from generation 10 equation (1) and the uniform two-prime upper sieve: O(log X) eligible Fibonacci shifts, diagonal O(X), and per fixed shift total singular weight O(log X+log log X)=O(log X), giving O(X) off-diagonal. The same sieve handles primes near zero, as in that note. Pointwise Z(n) <= sum_t h_F(n-C_t) over the J selected rows. Cauchy--Schwarz gives

    sum_{n<=X} Z(n)^2 <= J sum_t sum_{n<=X} h_F(n-C_t)^2 << X J^2.

This estimate is independent of J and the locations of the chosen rows. At most X integers in the interval can carry a value less than c'_M J/2, hence their total mass is at most c'_M XJ/2. The remaining mass is at least c'_M XJ/2. A second application of Cauchy--Schwarz gives at least c''_M X members with Z(n)>=c'_M J/2. Divide by the number of members of R mod M in the interval, asymptotic to X/(2M), to obtain 1. All constants can be weakened for rounding. In particular the claim holds uniformly even if the admissible rows change with X, and requires only one unit index class per row, not a common class for the entire family.

## Proof of upper bounds and exact dichotomies

If n belongs to R mod M and its witness uses an odd prime p not dividing M, then gcd(R-F_s-C_t,M)=gcd(p,M)=1. Consequently its row t belongs to A(M,R). All witnesses with p dividing M use one of finitely many primes; for n<=X they account for at most O_M((log X)^2) triples altogether because F_s,C_t<=X both have O(log X) eligible indices. This also bounds the number of represented members if A is empty.

For each admissible row t with C_t<=X there are O(log X) possible s and, for each pair (s,t), at most pi(X)=O(X/log X) primes, even before restricting to the progression and interval. Thus the total indexed first moment over the progression interval is O(X J_+(X)+O_M((log X)^2)). Dividing by its asymptotic size X/(2M) proves 2.

If A is nonempty then J_-(X)>=1 eventually and 1 supplies a positive fraction in [X/2,X], hence also positive lower relative natural density in the cumulative progression. If A is empty, the polylogarithmic bound proves density zero. If A is infinite, J_-(X) tends to infinity and 1 supplies the claimed diverging threshold. If A is finite, the indexed first moment bound and Markov's inequality show that the fraction with a(n)>=b(X) is O_M(1/b(X)) for every b(X)->infinity. Since z(n)<=a(n), no positive fraction can have a diverging number of distinct primes. This completes the dichotomies.

## Significance and limitations

Earlier W39 results proved sufficient conditions for many witnesses from a common Fibonacci residue and special Catalan constructions (the 19/28 prime-count and radical lower bounds). This generalizes their counting step to arbitrary local row-admissibility and supplies the converse, including a polylogarithmic support bound under a complete local obstruction. It reduces the progression-density question exactly to whether A(M,R) is empty or infinite; resolving that arithmetic question for all M,R remains open in this work. Even a universal nonemptiness theorem would not prove that every integer is represented. The concrete positivity ECPP check and finite census are separate from this statement.

The finite regression independently enumerates Fibonacci pair periods and the gcd predicate, compares recurrence and binomial Catalan inventories, checks that each prime witness outside admissible rows must divide M, and verifies distinctness of the large-Fibonacci-shift construction for finite instances. It tests arithmetic bookkeeping only, not the asymptotic analytic inputs. Prior art: the earlier W39 positive-proportion proof, Lee Lemma 3 (https://arxiv.org/abs/1011.0173), generation 10 uniform singular-weight estimate, ordinary PNT in fixed progressions. No claim of external novelty or independent analytic review.
