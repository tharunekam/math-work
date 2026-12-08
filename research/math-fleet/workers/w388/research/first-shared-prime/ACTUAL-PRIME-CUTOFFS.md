# Prime-rich boundary multipliers for genuine maximal covers

Let Y(x) be the largest H for which a residue class at every prime ≤x covers 1,…,H. Write P(v) for the least prime strictly above v. For real C>0 fixed, a necessary arithmetic condition for a new prime q to hit two same-parity sites on opposite flanks of an original H-interval is

    x < q ≤ x+D,        H < 2m q ≤ H+CD

for some integer m≥1. Write Δ for the smallest possible D and put M=floor(H/(2x))≥1, η=H/(2x)−M, t=H/(2M), and d=x min(η/M,2(1−η)/C).

We now take **H=Y(p) at the actual prime cutoff x=p**. The following estimates do not randomize H or its fractional phase.

## Counting true optimizing lengths

For consecutive primes p,p′, take an assignment attaining Y(p). Keep all of its rows and assign p′ the class of Y(p)+1. Consequently Y(p′) ≥ Y(p)+1. In particular the integer Y(p) is injective on prime cutoffs.

Fix a dyadic block X≤p≤2X and a positive integer K. For any set of integers B the count of prime cutoffs with 1≤M≤K and floor(Y(p)/(2M))∈B is at most

    Σ_{m=1}^K 2m |B| = K(K+1)|B|.

For a fixed quotient n and level m, the possible distinct values of Y(p) are 2mn,…,2mn+2m−1. The count is valid for adversarial dependence between Y(p), its phase, and p. More explicitly, the code m(m−1)+(Y(p) mod 2m) takes values 0,…,K(K+1)−1, with disjoint level ranges. The quotient and this code recover the entire value and hence its prime cutoff.

## Actual prime cutoffs

Fix A,B>0 and sufficiently small ε>0, put θ=1/20+ε and L=4^θ X^θ. Outside O_(A,B,ε)(X/log^B X) prime cutoffs p∈[X,2X], the following holds whenever 1≤M≤(log X)^A:

1. The first possible cross-flank label has multiplier M or M+1. Its threshold satisfies 0≤Δ−d≪_C ML.
2. For D=d+max(1,2(M+1)/C)L there are ≫_ε X^θ/log X **distinct** eligible primes from a single one of these two multipliers. Every eligible label at or below this D uses only M or M+1 for all sufficiently large X (depending on A,C,ε). This supplies an entire interval of early order statistics.

The oracle is Jia's primary theorem, *Almost all short intervals containing prime numbers*, Acta Arithmetica 76 (1996), pp. 21–84, theorem on p. 21 ([DOI](https://doi.org/10.4064/aa-76-1-21-84)). For any large fixed E, all but O(X/log^E X) integers n in each of [X,2X],[2X,4X] have ≫_ε X^θ/log X primes in (n,n+n^θ). Adjusting the two end integers does not affect the estimate. Apply this first to n=p and then n=floor(t), using the counting lemma and K=⌊(log X)^A⌋. Taking E>B+2A+2 gives the stated exceptional count. A prime strictly above floor(t) is strictly above t. The open intervals from p and t of length L contain all the indicated primes.

The continuous infimum for m=M is d₋=t−p, and for m=M+1 it is d₊=2p(1−η)/C. Choose a branch attaining d=min(d₋,d₊). For m=M the primes above t cost at most d₋+max(1,2M/C)L. For m=M+1 the primes above p cost at most d₊+max(1,2(M+1)/C)L. To exclude lower multipliers when M≥2, their first coordinate alone is strictly larger than d₋+t/(M−1)≥d+t/(M−1). The latter extra term dominates the entire O_C(ML) allowance. For m≥M+2 the second coordinate is strictly larger than d₊+2p/C≥d+2p/C, again beyond that allowance. If M=1 no lower multipliers exist.

For x=p, H=Y(p), the new assertion improves the all-x forward-prime-gap scale O(x^0.525) to the almost-all scale O(X^(1/20+ε)) inside the indicated range of optimizing lengths. It controls arithmetically possible labels; a real double hit still depends on the actual surviving sites and their divisibility. The estimate does not prove Y(p)≤p(log p)^A for all or almost all p, and does not assert any distribution for the fractional parts of Y(p)/(2p).

## An average even with the exceptional cutoffs included

Let g(v)=P(v)−v. A consecutive prime gap of length G contributes at most G(G+1)/2 to the sum of g(n) over its integer starting positions. Stadlmann's theorem gives Σ_{p_j≤5X}(p_(j+1)−p_j)²≪_ε X^(1.23+ε). Therefore Σ_{X≤n≤4X}g(n)≪_ε X^(1.23+ε). Since g(t)≤g(floor t), the same level count gives

    Σ_{X≤p≤2X, 1≤M≤K} (Δ(p,Y(p))−d(p,Y(p)))
       ≪_(C,ε) K³ X^(1.23+ε).

This is an unnormalized sum over the actual prime cutoffs meeting the growth restriction. No lower density assumption on those cutoffs enters the proof. It follows from Δ−d≤max(1,2(M+1)/C) max(g(t),g(p)), and the quotient multiplicity at most K(K+1). The prime-gap moment is from Julia Stadlmann, [On the mean square gap between primes](https://arxiv.org/abs/2212.10867). The preceding density and order-statistic estimates use Jia instead.
