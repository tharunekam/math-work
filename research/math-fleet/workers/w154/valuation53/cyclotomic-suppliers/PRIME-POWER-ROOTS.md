# Root primes of free prime-power parts and classification of the 3-power parts

Let n be an even unitary perfect integer, a=v₂(n)=2^t m with m odd, and q^j a prime power dividing m, j≥1. Write L=2^t q^(j−1), X=2^L, and C=(X^q+1)/(X+1). C is the q^j cyclotomic factor of 2^a+1. A prime is ordinary if it is odd and occurs exactly once in n. In a free part, C is squarefree with ordinary prime factors, and all odd factors of p+1 for a descendant p are ordinary. The construction, partition and cancellation follow the [general divisor-budget proof](GENERAL-DIVISOR-BUDGET.md).

Every prime divisor p of a free C satisfies

    p ≥ 2^ceil(L/(q−2)) · (X−1) + 1.

In particular a 3-power part is free **exactly when t=1, j=1, and 7 and 13 each divide n exactly once** (with 3^j dividing m as assumed). In this case C=13 and its entire part consists of 13 and 7. Thus among the v₃(m) parts indexed by positive powers of 3, all must contribute a repeated-prime charge except for this one explicitly characterized possibility. This concerns ambient unitary perfect integers with arbitrary repeated odd primes. The case occurs for 87360.

## A bound for each individual root

For the ordinary part S let W be the product of (v+1)/v. The cancellation identity gives W·C=2^K. Now C/X^(q−1)=(1+X^(−q))/(1+X^(−1)) is strictly between 1/2 and 1. Since 1≤W<2, W·C/X^(q−1) is an integral power of two strictly between 1/2 and 2. Thus it is 1. In particular W=(1+X^(−1))/(1+X^(−q))<1+1/X. Each vertex v of S satisfies v>X, including every descendant of the root under consideration.

Take the entire ordinary descendant tree T of any vertex v in S. Its vertices are distinct because an ordinary prime has a unique supplier. Every odd factor of a numerator w+1 in T is an ordinary child in T, occurring exactly once. Cancelling all descendants leaves the identity

    v W(T) = 2^K(T),      K(T) = ∑_{w∈T} v₂(w+1).

As v>X and 1<W(T)≤W<1+1/X, put A=2^(K(T)−L), an integer power of two at least 2. Then v=AX−b with 1≤b<A. In fact b=AX−v>0 and v>AX²/(X+1), so b<AX/(X+1)<A. This applies to every vertex, including a root with branching descendants.

Since p divides Φ_(2q)(X), the congruence AX≡b modulo p gives

    p divides H = (A^q+b^q)/(A+b).

This follows by evaluating the homogeneous alternating polynomial of degree q−1 at (b,A). It requires no modular division. The integer H is positive and H<A^(q−1) because b^q < b A^(q−1). On the other hand p≥A(X−1)+1. Therefore A^(q−2)>X−1, so A^(q−2)≥X. Since A and X are powers of two, A≥2^ceil(L/(q−2)), as claimed.

There is also a bound on the number of roots. Put h=ceil(L/(q−2)), let r be the number of distinct primes dividing C, and let c be the number of their trees containing a branch. Each root has K(T)≥L+h. A vertex y with two distinct children satisfies y+1≥2(X+1)², so a branched tree has 2^K(T)>X² and K(T)≥2L+1. The root trees partition S, and W C=X^(q−1) gives their total exponent exactly. Hence

    r(L+h) + c(L+1−h) ≤ L(q−1).

For q≥5, q−2 is odd, greater than one and coprime to L=2^t q^(j−1). Thus h>L/(q−2) and r≤q−3. This holds even at the first level and for small X. In particular a free 5-power part has at most two roots. At most one of its root trees can branch, since two branched trees alone would contribute at least 4L+2 against a total of 4L.

In the earlier case t=1, q≥11 and j≥2, the specific compulsory chain vertices can be identified as nonroots by an additional congruence. The reduction X=4^(q^(j−1))≡4 mod q gives C≡1 mod q. For a prime p|C the order of 4 modulo p is 2q^j: it divides 2q^j and does not divide q^j; if it divided 2q^(j−1), then X≡−1 mod p and C≡q mod p, forcing p=q. Thus p≡1 mod q. The vertices 2X−1 and 4X−3 are 7 and 13 mod q. Every long-chain vertex 1+2^(d−2)(4X−1) is 1+15·2^(d−2) mod q. None can be a root. This uses the full tree of actual ordinary factors.

## The case q=3

Here C=X²−X+1, and the bound for each of its prime divisors is exactly C. Thus C itself is prime and is the only root. Every vertex of its tree is at most C<X². No vertex can branch. For 1≤k≤L define c_k=1+2^k(X−1). The root is c_L. For k≥2, c_k+1=2c_(k−1), and the odd factor c_(k−1)>1 must be prime. An odd prime square dividing that factor would repeat an ordinary prime, while two distinct prime divisors would give a branch. Thus all c_k are prime. Finally c_1+1=2X is a power of two.

The following elementary argument classifies these chains for every positive integer L. Write L=Dv with D its largest power-of-two divisor and v odd.

* If v≥3, take k=2D−1≤L. Modulo F=2^D+1 we have X≡−1, so c_k≡1−2^(2D)≡0. This is a proper factor since X≥2^(3D)>F.
* Otherwise L is a power of two. If L≥10, the order of 2 modulo 11 is 10, which does not divide L. Hence X−1 is invertible modulo 11. The ten powers 2^k for 1≤k≤10 include −1/(X−1) modulo 11, giving a proper factor 11 of one compulsory c_k.
* At L=8, c_1=511=7·73. At L=4, c_3=121=11². The only complete prime chains are [3] for L=1 and [7,13] for L=2.

In the ambient unitary-perfect problem L=1 forces t=0,j=1 and 3|m=a. Since a/3 is odd, 9 divides 2^a+1, by 2³≡−1 mod 9. The factor 3 cannot be ordinary, which rules out this case. If L=2, then t=1,j=1. The binary component supplies C=13. When 13 and 7 are ordinary, 13+1 supplies 7 and 7+1 supplies only 2, so this part is free. Conversely freeness entails both are ordinary.

The exact script checks the order modulo 11, proper-factor witnesses through L=8192, and the occupied 3-power levels of the five specified known unitary perfect integers. The proof for unbounded L is the argument above. Graham previously used Mersenne-ending paths for the squarefree odd-part classification. Here the assumption is on a single factor of the binary component. This research result currently has a written independent review and an arithmetic replay. [Graham, 1989](https://www.fq.math.ca/Scanned/27-4/graham.pdf)

```sh
python3 verify_prime_power_roots.py
```
