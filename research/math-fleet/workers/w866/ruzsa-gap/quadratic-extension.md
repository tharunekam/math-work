# Quadratic extension of the Ruzsa gap

Under the definitions in whole-gap.md, every primitive root g modulo every prime
p≥7 gives a cyclic Ruzsa set with at least 2p+1 consecutive empty positions.
In particular h(p²−3p−1)≥p−1. The interval size in terms of k=p−1 is k²−k−3.

Put m=p−1, x=g⁻¹, a=1/(x−1), d=1−x³, t=1/d. All arithmetic below is in Fp.
The denominators are nonzero since x has order m≥6. Let S(F)=sum_{u,c} P(u,c) F(u,c)
for the 2m-window polynomial P. The required six moments, in monomial order, are

    S(1)=−2               S(u)=−3                 S(c)=−2a
    S(u²)=−5              S(uc)=−(4x−2)a²         S(c²)=−2a².

**Derivation.** With y_k=g^k the two factors at positions k,k+m have intercepts
k,k−1 and slope y_k. The homogeneous coefficient in degree 2m−2 is the sum over
unordered distinct positions i,j of their intercept product times
H/[(u−y_i c)(u−y_j c)] for H=(u^m−c^m)^2. A factor (u^m−c^m)/(u−yc) has
coefficients y^r on u^(m−1−r)c^r for r=0,…,m−1. Thus in the product of two
such factors, the coefficients at c^m,c^(m−1),c^(m−2) respectively are

| slopes | c^m | c^(m−1) | c^(m−2) |
| :--- | ---: | ---: | ---: |
| distinct y,z | −1 | 0 | −1/(yz) |
| identical y=z | −2 | −1/y | −2/y² |

This follows by summing the complete geometric progression in y/z and deleting
zero, one, or two endpoints as the convolution requires. The total degree in each
moment is at most 2m+2<3m, so the bivariate power-sum extraction still uses only
[u^m c^m]. All central coefficient identities below therefore compute S directly.

The 2m original intercepts are two copies of Fp with −2,−1 omitted once. Their
sum is 3, their sum of squares is −5, and their total unordered pair product
is 7. The extra equal-slope products sum to sum_k k(k−1)=−2. They give S(u²)=−5.

The middle column yields S(uc)=−sum_k k(k−1)x^k=−(4x−2)/(x−1)^2.
This uses two formal derivatives of sum_{k=0,…,m−1}X^k=(X^m−1)/(X−1) before
specializing to X=x. One derivative gives sum_k k x^k=m/(x−1)=−a. Hence the
sum S_B of the normalized intercepts B_i=i/y_i is −2a; the degree 2m−1
coefficient computation in whole-gap.md similarly gives S(c)=S_B. In the
c^(m−2) column S(c²) is minus the unordered products of B_i, and minus the
products of the two normalized intercepts at each equal slope. Now
sum B_i² = sum_k [(2k(k−1)+1)x^(2k)] = 2 sum_k k(k−1)x^(2k),
as x²≠1. These terms cancel to give S(c²)=−S_B²/2=−2a².

**Gap obstruction.** Suppose the maximal empty length is at most 2p=L+2,
where L=2m. Every empty L-window then lies inside a unique maximal window of
length L or L+2 because a maximal window of length L+1 would have its two
occupied boundary points separated by 2p, impossible by injectivity mod p.
The length L case has coordinates A=(2+a,a), by its two occupied neighbors.
In the L+2 case let r=0,1,2 be the offset of our starting position within the
maximal window. Its occupied neighbors have indices −r−1 and L+2−r. Their
equations are u−r−1=c x^(r+1) and u−r=c x^(r−2), forcing
B_r=(r+t, x^(2−r)t). This argument only needs inclusion of the support.

Define Q(u,c)=(xc−u+1)(d[(1+x+x²)c−u+2]−x(1+x)).
The first factor vanishes at A and B_0. The second factor vanishes at B_1
and B_2 by substitution using (1−x)(1+x+x²)=d. Thus S(Q)=0.
Expanding Q in the six displayed moments gives S(Q)=−x(x²+1)/(x−1).
This cannot vanish since x has order m>4. The contradiction proves the result.

The Python checker in this folder verifies the six moments, the conic evaluation,
and the cardinality/difference conditions independently by enumeration. In addition
to those finite checks, the ordinary proof above applies to every prime p≥7.
