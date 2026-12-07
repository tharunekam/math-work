# Complete reciprocal-orbit searches from the rational S-unit equation

For any primitive positive coefficient triple with six positive integer inputs, every common integral reciprocal presentation of its origin and six inputs satisfies both of the following conditions.

* The radical of K V (K+V) exceeds 100,000.
* At least one prime divisor of K V (K+V) exceeds 17.

Here K,V are the two factor products in [the reciprocal construction](../ReciprocalHuff.md). The first conclusion ranges over every prime set with product at most 100,000. Both conclusions allow unbounded exponents. In fact at most three positive inputs coexist in any of the presentations covered by these two searches.

## Reduction to four rational numbers

Put L=V/K and orient the reciprocal ratios R=l/k≥1 and S=w/n>1. Then R(S−1)²=L S(R+1)². With z=(S−1)/(R+1) the positive branch satisfies

    z²=L S/R,     R=L(1+z)/(z(z−L)),     S=z(1+z)/(z−L).

The positive numerator in the formula for R gives z>L. Let P be the set of primes dividing K V (K+V). Then L, 1+L, R,S, and z are P-units. At a prime outside P both 1+z and z−L have nonnegative valuation. Their quotient S/z and their difference 1+L have valuation zero. Consequently both valuations vanish. The six nonzero pairwise differences of −1,0,L,z are all P-units.

Conversely take positive L,z such that L,1+L,z,1+z and z−L are P-units, z>L and R≥1. The displayed formula gives the required squared reciprocal equality with the correct positive signs. Sort pairs by their common L and their square classes κ=sf(Rnum Rden), ν=sf(Snum Sden). Necessarily [ν]=[Lκ]. Taking K=κ, V=κL gives positive rational k,l,n,w by taking the indicated square roots of K/R, KR, V/S, VS. A common P-smooth multiplier clears every denominator and scales K,V by its square. Thus these groups supply all simultaneous factorizations in question. The endpoints on the normalized line with roots 0,1,1+L are 1+z and 1+Rz, since lw/K=Rz and kw/K=z. Include R=1 as a possible source. At each named origin O the coefficient reciprocals are proportional to O, O−1 and O−1−L. Scale to primitive integers a,b,c, test the actual normalized coordinate difference divided by the corresponding slope, and verify each retained original integer square. The six marked destinations require six distinct proper pairs by the reciprocal involution. The source can share a pair with one of them.

There is also an explicit support test before constructing a reciprocal presentation. L=a(c−b)/(c(b−a)). For a marked x (also x=0), on one endpoint z=a(1+bx)/(b−a), 1+z=b(1+ax)/(b−a), and z−L=ab(1+cx)/(c(b−a)). The other endpoint is L(1+z)/(z−L). Hence the two conclusions above apply in particular to the radical/prime support of abc(b−a)(c−a)(c−b) times all three linear factors at the six inputs. Their positivity and the original square equalities assure common square classes.

## Completeness of the finite input

Positive P-units z with 1+z a P-unit are precisely a/b and b/a for the primitive positive P-smooth triples a+b=c, 0<a≤b. We independently generate integer solutions through c≤10¹², check every triple exactly, and compare the number of distinct triples with the published *complete*, symmetry-normalized count. Equality of the counts proves equality of the sets without assuming an upper bound on the largest solution. The same argument applies to a radical bound across all prime sets. Rafael von Känel and Benjamin Matschke tabulate both cases; de Weger independently covered the first six primes. [Author database, S-unit Tables 1 and 2](https://bmatschke.github.io/solving-classical-diophantine-equations/)

For the first five, six and seven primes the complete primitive counts are 190, 545 and 1,433. For radical at most 1,000, 10,000 and 100,000 they are 354, 2,362 and 13,902. To generate with prescribed primes, two of a,b,c have supports no larger than the third. Enumerate all disjoint such supports, all corresponding prime-power products, and test the sum and positive difference. The radical producer additionally requires the third number to use exactly the remaining primes. Dividing by all support primes validates every saved triple.

The graph filter modulo 2³¹−1 retains every actual ratio z/L, since z/L−1 and z/L are P-units and hence z/L belongs to 1+W, where W is the complete positive unit list. The final check removes any modular collisions by exact division. The independent radical program tests the integer cross-difference with integer arithmetic directly. Its recorded minimal radical for each row includes all primes in the two ABC triples and the cross-difference. A normalized system occurs for a squarefree product H precisely when those minimal row radicals divide H. Repeated identical row sets can be processed once. In the radical search only systems with at least three proper rows need origin testing for the asserted maximum.

## Measured results

| Prime set | Normalized slopes | Compatible rows | Square-class systems | Named origins | Largest positive list |
|---|---:|---:|---:|---:|---:|
| First five | 379 | 5,037 | 3,720 | 10,020 | 2 |
| First six | 1,089 | 27,462 | 19,329 | 54,800 | 3 |
| First seven | 2,865 | 122,799 | 85,544 | 245,360 | 3 |

For the first six and seven primes the two three-input sublists are (1,5,26) at 1,4,24 and (1,7,22) at 2,17,23. The full original integer ordinates are 18,105,1375 and 45,900,1404. The prime-support condition can omit actual inputs of a known model.

Across all squarefree products at most 100,000 there are 238,135 distinct compatible reciprocal rows and 91,530 named origins checked in the three-or-more proper-orbit portion after deduplication. Exactly 3 such origins attained three inputs. The largest number of proper reciprocal rows at fixed common support was eleven. The output's per-model union can include inputs obtained on different prime sets; the numerical bound uses simultaneous inputs from a single fixed prime set.

The unrestricted problem of six positive integer inputs remains open. These results concern the common smooth reciprocal presentation including its source.