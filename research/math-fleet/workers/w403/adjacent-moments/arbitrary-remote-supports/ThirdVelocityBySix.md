# A third physical velocity by six times the minimum

**Every nonconstant positive collision ray has at least three distinct velocities in $[u,6u]$, where $u$ is the smallest moving velocity.** The fixed bases, positive velocity multiplicities, and integer offsets are unrestricted. The previous iterative one- and two-class cutoff placed the third velocity by $16u$. This sharper bound uses the fact that both of the two candidate classes actually contain a mark.

The [one-class coefficient obstruction](FourthCoefficientObstruction.md) gives a second speed $b\le4u$. If $u$ does not divide $b$, the two atoms require a second representation of $u+b$. This necessitates another physical velocity by $u+b\le5u$. Now suppose $b=qu$, with $q=2,3,4$, and no third velocity occurs through $6u$. Divide the degree coordinate by $u$. The coefficient rows in degrees $0,1,\ldots,6$ use precisely the two velocities $1,q$ and the fixed base.

Let $m,n$ be the least offsets across both sides in the two classes. At degree 1 equality forces both sides to have least offset $m$. Their singleton multipliers are respectively $W_2(C)$ and $3W_4(B)$, both odd. Put $t_q=\binom q2+\nu_2(q!)$. The contribution of a pure $q$-element selection of class 1 to degree $q$ has valuation at least $qm+t_q$. Indeed offsets of distinct marks in a class rise by at least one, their ordinary prefactor contains $q!$, and the exceptional prefactor $(3)_q$ is a multiple of $q!$. The fixed-base moment is odd.

If $n<qm+t_q$, both degree-$q$ singletons must therefore attain the same least offset $n$. At degree $q+1$ the mixed selection has valuation exactly $m+n+1$ on the ordinary side and $m+n+2$ on the exceptional side. Its fixed-base multipliers are $2W_3(C)$ and $12W_5(B)$. The only other contributions select $q+1$ unit-class marks and have valuation at least $(q+1)m+t_{q+1}>m+n+1$. This contradiction proves
$$
 n\ge qm+t_q.
$$

Subtract $m$ times the reduced degree from each moving offset. Every unit-class mask is odd, and both $q$-class masks have zero low $t_q$ bits. The two fixed masks are even because their actual exponents are positive. These constraints remove spurious limiting profiles in which the required unit class disappears to arbitrarily high offset.

For each of the three cases, [the executable certificate](verify-third-speed.cjs) forms the literal subset factorial moments through degree six. At depth $h$, it tests every possible lift of the known low masks modulo $2^{2h}$. After the common factor $2^h$, the system is linear for the unknown high words: two new high marks have product divisible by $2^{2h}$. The coefficients are $W_2$ or $-3W_4$ for the complementary grade. Pairing every admissible projected next bit with the required zero bits gives these finite trees.

| Second speed | Zero low bits | Modular systems | Closing precision |
|---:|---:|---:|---:|
| $2u$ | 2 | 226 | 22 bits |
| $3u$ | 4 | 48 | 18 bits |
| $4u$ | 9 | 18 | 16 bits |

All three frontiers are empty. The [integer ledger](third-speed-check.json) was reproduced both by direct subset dynamic programming and by the prior class-by-class elementary-symmetric evaluator. Run `node verify-third-speed.cjs` to replay it.

For a five-class profile, the [smallest velocity divides the other four](FiveShareSmallestVelocity.md). Normalize it to one. Among the 52,812 candidate spectra of that type from the [structural enumeration](verify-five-structure.cjs), 5,238 have their third entry at most six. Their largest entry is at most 96, which also follows directly from the previous $4u_{\max}$ discrepancy for three and for four classes. This shrinks the remaining five-velocity problem. The full registered adjacent-support problem of @kamijyojapan remains open.
