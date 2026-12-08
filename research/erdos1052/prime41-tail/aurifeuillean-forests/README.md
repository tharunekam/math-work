# Aurifeuillean binary-sector forest 41-valuation obstruction

Session sess-20261208-1855-9d060f. Research only. The registered repeated-41 H2 asks for a uniform upper bound on the binary exponent; this supplies a new necessary structure, not that upper bound.

## Inputs

Use the canonical balance and unique ordinary supplier law in [handoff.md](../handoff.md) and the [two-forest split](../forest-valuation-split/README.md). Write a=2u, u odd. Every divisor d>1 of u is 1 or 3 mod 8 and is at least 1523, using the existing divisor classes and finite obstructions. The binary factor 4^u+1 supplies 5 exactly once, and 5 supplies 3. All its prime divisors are ordinary (41 is excluded by the registered residue restriction). In the directed forest, a supplier has edges to its ordinary prime children, every ordinary vertex has a unique supplier and ordinary edges strictly decrease. The subtree rooted at 5 is exactly {5,3}. For any squarefree divisor G>1 of 4^u+1 coprime to 5, let U be the disjoint forest of descendants rooted at its prime divisors. Then U avoids 3 and 5 and
```
2^B 41^V = G E_U,
B = sum_{p in U} v2(p+1), V = sum_{p in U} v41(p+1),
E_U = product_{p in U}(1+1/p).
```
Cancel each internal ordinary child once to prove the identity. The full Euler balance gives E_U < 2/E_{3,5}=5/4. The same bound applies to the product of Euler factors of any pairwise disjoint such forests.

## Split every odd divisor of the half exponent

Let d=2m+1 divide u with d>1, t=2^m. Then m>=761. Set
```
F_- = 2t^2-2t+1, F_+ = 2t^2+2t+1,
F_- F_+ = 4^d+1.
```
Their gcd divides 4t, so is 1. Odd-multiple divisibility makes both factors divisors of the binary factor. Exactly one contains 5, to valuation one by ordinary supplier uniqueness. For d=1 mod 8 this is F_+; for d=3 mod 8 it is F_- (reduce t modulo 5). Define h_±=5 on that factor and 1 on the other, and G_±=F_±/h_±. Both exceed 1, are coprime to 5 and to one another. Let B_±,V_±,E_± denote their forest quantities. Put C_±=F_±/2^d=1±1/t+1/(2t^2). Exact normalized ratios satisfy
```
R_± = h_± 2^(B_±-d) 41^V_± = C_± E_±,
63/64 < C_± < 65/64,
63/64 < R_± < 325/256,
R_- R_+ < (5/4)(1+4^(-d)).
```
These bounds hold already for m>=10. In the no-5 sector, V=1 or 2 is impossible: the adjacent dyadic shifts of 41 or 1681 straddle the interval without entering it. At V=0 the only possible shift is R=1, B=d. This immediately contradicts C_+>1 when the no-5 sector is F_+. For the smaller sector a separate uniform argument is needed.

## Uniform exclusion of a 41-free smaller no-5 sector

Suppose G=F_- and V=0. Then B=d and E_U=2t^2/F_-. For any vertex p of this forest,
```
1/p <= E_U-1 = (2t-1)/F_-,
p >= F_-/(2t-1) > t-1.
```
Since p is odd and t even, p>=t+1. Each root q divides 4^d+1, so -1 is a square modulo q and q=1 mod 4. Hence v2(q+1)=1. Its successor has no 41 factor and is twice the product of its ordinary children. At least one child exists (q>1). Thus q>=2t+1. Two roots would have product at least (2t+1)^2>F_-, impossible. The only root must be the prime F_- itself.

Write Q_k=1+2^k(t-1), 1<=k<=m+1. Then Q_{m+1}=F_-. For k>=2, Q_k=1 mod 4 and its successor Q_k+1=2Q_{k-1} has exactly one factor 2. The forest contains no 41 valuation. Every ordinary child is >=t+1, so there cannot be two children: Q_k+1<=F_-+1<2(t+1)^2. There is therefore exactly one child, necessarily Q_{k-1}, which is prime. Inductively every Q_k, k=1,...,m+1, is prime.

But the order of 2 modulo 11 is 10. Unless t=1 mod 11, some k in 1,...,10 makes 1+2^k(t-1)=0 mod 11. Since Q_k>=2t-1>11, that vertex is composite. Thus 10 divides m, in particular 5 divides m. With x=2^(m/5)>1, the chain contains Q_m=t^2-t+1=x^10-x^5+1. The identity
```
x^10-x^5+1 = (x^2-x+1)(x^8+x^7-x^5-x^4-x^3+x+1)
```
exhibits the proper divisor x^2-x+1, which is >1 and strictly smaller than x^10-x^5+1. Contradiction. This rules out V=0 for either no-5 sector, uniformly, not just for a finite list of d. In particular every such sector has V>=3.

## The companion and the combined deficit

For the sector with h=5, V=1 is impossible by the same adjacent-shift argument on 205. If V=0, R=5/4 is the only possible shift. When this is the smaller sector (d=3 mod 8), R=C_- E_- <5/4, contradiction. Consequently for d=3 mod 8, V_-+V_+>=2+3=5.

When d=1 mod 8, the larger sector has h=5. If it has V_+>=2, the same combined bound follows. Otherwise V_+=0 and R_+=5/4, whence R_-<1+4^(-d). We have already proved V_->=3, so R_- cannot be 1 by unique factorization of 2 and 41. If R_->1, its distance from 1 is at least 2^(-d), since the denominator of 2^(B_--d)41^V_- divides 2^d. This contradicts the strict upper bound. Hence R_-<1. With k=d-B_->0,
```
2^(-k) <= 1-R_- < 1-C_- < 2^(-m).
```
Thus k>=m+1. Since R_->C_->1/2, we obtain 41^V_->2^(k-1)>=2^m. At m>=761, 41^142<2^761, so V_->=143. In particular the combined bound >=5 holds for every d.

## Disjointness and consequence

For distinct prime divisors r,s of u, gcd(4^r+1,4^s+1)=5: a common divisor is odd, 4 is invertible modulo it, and an integer Bezout relation for the odd r,s has coefficient sum odd, giving 4=-1 modulo the common divisor. Removing the unique 5 leaves disjoint sets of roots. Unique ordinary suppliers then make all their descendant forests disjoint. If omega(u) counts distinct prime divisors and D is the full binary forest's 41 valuation as in the prior split, we have D>=5 omega(u), in addition to the earlier independent D>=674. More specifically every prime divisor r has a no-5 Aurifeuillean sector with valuation >=3; both sectors combined supply >=5. If a larger 5-stripped sector for r=1 mod 8 has zero valuation, the no-5 sector supplies >=143 and satisfies 41^V>2^((r-1)/2). These are structural restrictions on every divisor, not an enumeration cutoff. They can be used to refine the binary-root supplier assignments. They do not bound u uniformly because neither the available 41 valuation nor the number of vertices is yet bounded.

## Verification

The companion exact Python script checks the small dyadic-shift exclusions, every residue of t modulo 11, the polynomial identity by coefficient multiplication, and the integer comparison 41^142<2^761. It also smoke-tests the elementary inequalities for m=10,...,99. The unbounded inequalities and forest proof above are mathematical arguments, not consequences of those smoke tests. The receipt binds the actual local run; no Lean theorem or stock verdict is claimed. The H1 stock run and partial H2 canonical integration were both queued when inspected; their existing watch rows and ownership are unchanged.
