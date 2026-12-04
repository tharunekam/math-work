# Exact reduction of forbidden four-set graphs on the vertex-balanced pair space

Status: complete ordinary algebra/combinatorics for the identities, norm bounds, and ranks below; not Lean checked. The numerical spectral inequalities at the end remain diagnostic observations.

Let n>=6, E={{a,b}:0<=a<b<n}, and use the Euclidean space R^E. Let V be the site/pair incidence matrix: V_(z,e)=1 if z is an endpoint of e. Write H0=ker V and P for its orthogonal projector. Then VV^T=(n-2)I+J, rank V=n, and dim H0=binom(n,2)-n.

Let B_D record ordinary positive differences b-a and B_S record sums a+b. Stack them into B, with 3n-4 rows. All matrices below involving forbidden sets concern DISJOINT pair vertices only; prescribed shared-vertex cubic entries are a separate part of a moment matrix.

## 1. Arithmetic-progression four-sets have bounded compressed size

Set U_(e,z)=1 exactly when e union {z} is a three-point ordinary AP. Let H be the adjacency matrix on distinct pair vertices whose union is a three-point AP. Let M_AP have entry equal to the number of AP triples in e union f when e,f are disjoint, and zero otherwise.

The exact identity is

M_AP = U V + V^T U^T - 2 H.

For disjoint pairs, the first two terms count the four possible triples. For intersecting distinct pairs whose union is an AP, each contributes 1 and H subtracts 2; all other intersecting entries and all diagonal entries vanish.

Consequently P M_AP P = -2 P H P. Every pair has at most three AP completions and each completion gives two neighbors in H, so ||H||<=6. Therefore ||P M_AP P||<=12.

Let A_AP be the indicator adjacency for a disjoint union containing at least one AP triple. A four-set with at least two AP triples has exactly two and is an affine copy, with positive scale, of one of

(0,1,2,3), (0,1,2,4), (0,2,3,4).

To see the classification, fix an AP (x,x+d,x+2d). A second AP forces its fourth point to be x-2d,x-d,x+d/2,x+3d/2,x+3d,or x+4d. These give precisely the three listed shapes, each of which has exactly two AP triples.

Let E_multi indicate such double-AP four-sets. Then A_AP=M_AP-E_multi. For any fixed pair and any one shape, its positions among the four points determine the scale and translation; there are at most six choices. Thus E_multi has maximum degree at most18 and

||P A_AP P|| <= 12+18 = 30,

uniformly in n.

## 2. All forbidden Sidon four-sets reduce to sum/difference incidence

Let H_chain connect the two adjacent equal-difference pairs in each AP triple. Its maximum degree is at most2. The disjoint-pair indicator A_par for a four-point parallelogram satisfies

A_par = B^T B - 2I - H_chain.

Indeed B^T B has diagonal2. Off the diagonal, shared ordinary difference creates exactly the shared-endpoint AP-chain entries, while disjoint equal differences or sums are exactly the three pairings of an ordinary four-point parallelogram.

An AP-containing four-set is also a parallelogram exactly when it is a four-term AP. In sorted order, a parallelogram has gaps x,y,x, and an AP triple occurs exactly when x=y. Let A_4AP indicate those disjoint-pair entries. Its maximum degree is at most6.

The indicator A_forbid of a disjoint four-set that violates strong Sidon therefore obeys the exact identity

A_forbid
 = B^T B + U V + V^T U^T
   - 2I - H_chain - 2H - E_multi - A_4AP.

Compressing to H0 kills the two vertex-incidence terms and gives

||P A_forbid P - P B^T B P|| <= 2+2+12+18+6 = 40.

This identifies B^T B as the entire order-n part of the unweighted forbidden-four-set operator on H0. It does not establish positivity after nonuniform block weights, cardinality corrections, or all prescribed cubic entries have been included.

## 3. Exact rank of the remaining arithmetic operator

Let G=B P B^T. Its label dimension is 3n-4 and its rank is exactly3n-9.

Indeed (alpha,beta) lies in ker G exactly when there is a site vector h with

alpha_(b-a)+beta_(a+b)=h_a+h_b, 0<=a<b<n.

Comparing pairs (i,i+3) and (i+1,i+2) gives
h_i+h_(i+3)-h_(i+1)-h_(i+2)=alpha_3-alpha_1.
Thus if g_i=h_(i+1)-h_i, then g_(i+2)-g_i is constant, so h is quadratic plus an alternating term.

Comparing pairs (i,i+4) and (i+1,i+3), at i=0 and i=1 (available for n>=6), kills the alternating term: for h_j=A j^2+B j+C+D(-1)^j, the comparison is 6A+4D(-1)^i, which must be independent of i. Thus h is quadratic.

For quadratic h, subtract alpha_d=A d^2/2 and beta_s=A s^2/2+B s+2C. What remains satisfies alpha_d+beta_s=0 on the bipartite difference/sum incidence graph. That graph has exactly two connected components, its two parity classes: the least available difference (1 for odd,2 for even) connects all sum labels of that parity. Each component contributes one constant. The kernel therefore has dimension3+2=5. V has full row rank, so h is unique for any label kernel vector and there is no additional ambiguity.

The nonzero spectrum on H0 is the nonzero spectrum of G. Its zero eigenspace in H0 has dimension binom(n,2)-4n+9.

## 4. The exact parity direction and the residual rank

Assume n is even and set p_(a,b)=(-1)^(a+b). Then Vp=-1, so

q=Pp=p+(1/(n-1))1,
||q||^2=n^2(n-2)/(2(n-1)).

Since p=B_D^T((-1)^d), q belongs to range(P B^T). Remove exactly its direction:

P_q=P-q q^T/||q||^2,
G_q=B P_q B^T=G-(Bq)(Bq)^T/||q||^2.

The remaining pair subspace has dimension binom(n,2)-n-1, and G_q has rank exactly3n-10. Its zero eigenspace still has dimension binom(n,2)-4n+9.

The parity vector q is not generally an eigenvector. Its exact Rayleigh quotient is

||Bq||^2/||q||^2 = n(2n-3)/(2(n-1)) < n.

For n=2m, the sums of squares of all odd difference/sum class sizes total2m^3; the even class sizes total m(m-1)(2m-1). Multiplying by (-1+1/(n-1))^2 and (1+1/(n-1))^2 respectively proves the formula.

## 5. Scope of the spectral diagnostic

For n=20,40,80,160,320, the top eigenvalues of G were respectively21.123269,42.949939,86.525248,173.635382,347.835322. Their top pair eigenvectors have squared overlap with q approximately .784406,.767406,.762493,.761211,.760888. Hence the largest mode is mixed, not a pure parity eigenvector.

After exact removal of q, the top eigenvalues were18.292769,38.409842,78.498526,158.566279,318.619089, all below n. This finite evidence does not prove the bound lambda_max(G_q)<n for every even n.

Exact integer matrix checks at n=8,12,20,32 verified every identity in sections1-2, all multiple-AP shapes, and the degree bounds. These checks concern the unweighted forbidden-four-set graph; they do not produce a quartic moment extension or a proof of Erdos30.
