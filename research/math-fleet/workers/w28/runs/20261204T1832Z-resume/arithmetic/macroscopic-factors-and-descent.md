# Large factors of fixed-support totient solutions, and a descent at defect one

Let a and b be fixed positive integers, k a fixed nonzero integer, K=|k|, and S a fixed finite set of primes. Consider positive integers m satisfying

    N = bφ(m) = am+k > 0,     every prime dividing N belongs to S.

**Large-factor classification.** Fix η>0. Apart from finitely many m, every prime p dividing m for which p≥N^η satisfies

    N/K = (p−1)^h

for a positive integer h; h is even when k>0 and odd when k<0. More precisely, every p outside this explicit power relation has log p = o(log N), uniformly among the solutions and their prime factors for these fixed a,b,k,S. No uniformity as S varies is asserted.

**Proof.** It suffices to consider m large, p odd, p>K, and p−1>1. Primes not satisfying those restrictions are bounded, and N tends to infinity with m. Since p−1 divides φ(m), both p−1 and N have only prime factors in S. The rational number N/K is supported on the fixed enlargement S'=S ∪ supp(K). Put u=(N/K)^2 and v=(p−1)^2. Both are positive rational S'-units. At p, each is congruent to 1: p does not divide K, N≡k (mod p), and (p−1)^2≡1 (mod p). Thus the p-adic part of their logarithmic common-divisor height is at least log p.

Use P. Corvaja and U. Zannier, *A lower bound for the height of a rational function at S-unit points*, Corollary 1, specifically inequality (1.3), https://arxiv.org/pdf/math/0311030 . For any ε>0, outside a finite set of multiplicatively independent pairs in this fixed finitely generated S'-unit group,
    
    −Σ_w log⁻ max(|u−1|_w,|v−1|_w) < ε max(h(u),h(v)).

Here log⁻(t)=min(0,log t), and h is logarithmic rational height. Every summand after the outer minus sign is nonnegative, so log p is at most the left side. The height on the right is at most 2 log N + O_{a,k}(1), since p≤m=(N−k)/a. Each exceptional pair (u,v) recovers at most one (N,p) with N>0 and p>2. Taking ε smaller than η/3 rules out independent pairs with p≥N^η for all sufficiently large N. This application requires no rate for the finite exceptions.

For the remaining dependent pair, N/K and p−1 are positive, greater than one, and multiplicatively dependent. Some positive integer power of the rational N/K equals a positive integer power of p−1. Hence N/K is an integer: a denominator in lowest terms would persist on taking powers. Unique factorization gives an integer U≥2 and positive integers g,t with N/K=U^g and p−1=U^t (their valuation vectors are positive multiples of the same primitive integer vector). If t had an odd divisor >1, U^t+1 would be composite. Thus t is a power of two. The order of U modulo p is exactly 2t: U^t≡−1 and any proper divisor of 2t divides t. As U^g≡sgn(k) (mod p), for k>0 we have 2t|g, and for k<0 we have g≡t (mod 2t). This gives the claimed power with h=g/t and its parity.

The same reasoning, including the power and parity conclusions, is elementary whenever the two positive numbers are dependent; only the exclusion of large independent factors uses the cited theorem.

## What the exceptional powers mean arithmetically

For p>K a square of p cannot divide m: it would give p|φ(m) and p|m, hence p|k. Put n=m/p and Y=p−1. Multiplicativity for the coprime factors n and p shows, when the exceptional power occurs,

    bφ(n)=K Y^(h−1),
    an=K (Y^h−sgn(k))/(Y+1),
    bφ(n)−an = K (Y^(h−1)+sgn(k))/(Y+1).

In particular h=2 and k>0 gives the **same defect** at n. The identity h=1 and k<0 instead forces an=K and bφ(n)=an. If no n realizes the central ratio a/b, this last case is impossible. For example no totient ratio equals 3/4: its reduced denominator divides rad(n), which is squarefree, whereas 4 is not.

Thus at a fixed positive defect, apart from the h=2 descent, every sufficiently large solution with the support assumption obeys p≤(N/K)^(1/4)+1 for every p|m. For independent factors apply the first theorem with η<1/4; for dependent factors use h≥4 even. For a negative defect at a nonattained centre, the corresponding bound is p≤(N/K)^(1/3)+1, since h≥3 is odd.

## Exact series reduction without any fixed-support assumption

Now specialize to a=3, b=4, k=1, and *remove* the assumption on S. For any actual solution set N_m=3m+1=4φ(m) and W(m)=1/log²(2N_m). If a prime p|m has N_m=(p−1)^2, there is a unique parent n=m/p, itself a solution, with

    p=3n+2=N_n+1,   m=n(3n+2),   N_m=N_n².

Indeed (p−1)^2−1=p(p−2)=3m gives 3n=p−2; squarefreeness of m follows from gcd(m,φ(m))=1. Conversely, for every solution n with 3n+2 prime, that prime is coprime to n (it is greater than n), and multiplicativity gives 4φ(n(3n+2))=(3n+1)^2=3n(3n+2)+1. The two constructions are inverse. A square N_m by itself is not enough: its square root plus one must be prime and divide m. Whenever this prime is present it is uniquely determined.

Call a root of this arithmetic chain primitive if it has no such parent. The solution set is the disjoint union of finite or infinite chains with primitive first terms: every parent is strictly smaller, and at most one child exists at each step. From a primitive n the j-th descendant, when present, has N=N_n^(2^j). Since N_n≥4,

    W(descendant j) ≤ (9/4) 4^(−j) W(n)       (j≥1).

Summing these terms and the first term gives the unconditional comparison

    Σ_primitive W(n) ≤ Σ_all actual m W(m) ≤ (7/4) Σ_primitive W(n).

The inequalities also hold for infinite extended sums by nonnegativity. The same comparison holds inside a fixed-support class, since squaring N neither adds nor deletes any prime factor. In such a class the search for convergence can therefore be restricted to the primitive solutions with all prime factors ≤N^(1/4)+1 outside finitely many cases. The chain reduction alone does not bound their number. In particular the qualitative common-divisor theorem supplies neither a summable error rate nor an estimate uniform over growing prime support. This is a paper argument; it does not settle the unrestricted series or the registered derivative assertion.
