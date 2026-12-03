# A precise finite Singer compression criterion

Prepared 2026-12-03 for the lower-bound lane of `Erdos30.erdos_30`.

## Status and purpose

This note isolates one concrete finite inequality whose proof would imply the full all-epsilon lower bound, without an unproved prime-gap input. The inequality is NOT proved here. The averaging identity, exact collision equations, trivial bounds, and conditional all-N deduction below are proved. No claim is made that the unproved inequality is known to hold, or that this restricted family must contain a solution to Erdős 30.

The construction has one integer length variable per deleted mark. It is more specific than asking for an arbitrary shorter Sidon ruler, and it admits exact finite checking.

## 1. What Singer structure does and does not supply

A Singer set D has q+1 marks in the cyclic group of order

    v = q^2+q+1,

and each nonzero cyclic difference occurs exactly once. In particular, its q+1 positive cyclic adjacent gap lengths are distinct and sum to v. This exact quadratic ambient size excludes the exponentially sparse family {2^j-1} from the preceding compression obstruction.

The four-mark example {0,1,3,9}, however, IS a Singer set modulo 13. Its failure to contract to a globally shortest ruler is not escaped by perfection alone. A unit dilation does escape it: multiplying by 2 modulo 13 gives {0,2,5,6}, of optimal span 6. We therefore allow choice of the unit multiplier before making deletions and changing gaps. We also allow deletion of marks and a quantified error, rather than require exact global optimality.

## 2. The restricted operation

Fix an even prime power q; ultimately q will run only through powers of two. Put n=q+1. Choose an affine copy of D and write its marks in cyclic order, with cyclic gaps g_0,...,g_(n-1), all positive integers and summing to v.

Choose r mutually nonadjacent marks in this cyclic order, where

    0 <= r <= q/2.

Call their index set T. Deleting a mark i merges its two incident gaps into one gap of length L_i. Nonadjacency means these pairs of incident gaps are disjoint. Thus there are r merged gaps and n-2r untouched original gaps. In particular, there is at least one untouched gap.

For each deleted mark choose an integer replacement length

    1 <= ell_i <= L_i.

Replace its merged gap by ell_i and leave every other gap unchanged. Choose an untouched gap as the outer cut, so it does not occur inside the resulting integer ruler. Call the replacement legal if the remaining

    k = n-r = q+1-r

marks have distinct positive differences. This is an integer Sidon condition; no Sidon condition in the new cyclic group is imposed.

Writing S(T)=sum_(i in T) L_i, the new cyclic circumference is exactly

    W = v - S(T) + sum_(i in T) ell_i.

The integer ruler's span is W minus the untouched gap used for the cut, and hence is strictly smaller than W.

## 3. The finite quantity and the desired inequality

Define R(D,r) to be the minimum, over the allowed affine copies, choices of T, untouched cut, and legal replacement lengths, of

    sum ell_i - [S(T) - 2rv/n].

This is a finite, nonempty optimization problem: taking ell_i=L_i makes no compression and preserves the original Sidon property after deleting marks. Its values are rational only because of the fixed normalizing term 2rv/n.

Here is the proposed sufficient inequality, stated precisely as an UNPROVED requirement:

> For every eta>0 there is C_eta such that, for every sufficiently large power of two q, one can choose a Singer set D_q with
>
>     R(D_q,r) <= r^2 + C_eta q^(1+eta)
>
> for every integer 0<=r<=q/2.

An explicit stronger form would be a single bound R(D_q,r)<=r^2+Cq(log q)^C with one absolute C. Neither form is established here.

The normalization records the actual joint requirement. One must simultaneously find a deletion pattern with adequate freed gap length and a legal replacement with small total residual length. Proving those two assertions for unrelated deletion patterns would not suffice.

## 4. What is presently proved about this quantity

### 4.1 The available gap length has the right first-order average

There exists a nonadjacent T of size r with

    S(T) >= 2rv/n.

Proof: fix any nonadjacent r-subset of the n-cycle, for example indices 0,2,...,2r-2, and rotate it through all n positions. Each mark belongs to exactly r of these rotated subsets. Each gap is incident to two marks and is therefore counted exactly 2r times in the sum of the S(T)'s. The average is 2r(sum g_i)/n=2rv/n. At least one choice reaches the average.

This is a purely cyclic averaging fact, not yet a collision-control theorem. It uses only the gap sum, not the deeper Singer geometry.

### 4.2 The currently unconditional upper bound is much larger

Taking ell_i=L_i gives

    R(D,r) <= 2rv/n = 2r(q+1/(q+1)).

Thus the proposed inequality is already automatic, with a fixed constant, when r<=q^eta. The difficult range is r much larger than q^eta: there the trivial bound is of order qr, while the desired main term is r^2. This is exactly the missing compression gain; it has not been hidden in a rounding step.

### 4.3 A necessary residual-length constraint

Every merged gap lies inside the resulting linear ruler, because the chosen outer cut is untouched. Therefore its r replacement lengths are positive pairwise-distinct differences. In particular,

    sum ell_i >= r(r+1)/2.

The target residual budget r^2 is within a factor of two of this elementary necessary scale, before the contribution from selecting an above-average S(T). In addition, no replacement length may coincide with any other unchanged positive difference inside the linear ruler. These necessary conditions alone do not control the longer differences crossing several changed gaps.

### 4.4 All remaining collision constraints are explicit linear equations

Fix the affine copy, T, and untouched outer cut. List the retained original positions increasingly as b_0,...,b_(k-1), normalized so b_0=0. A merged gap i lies between two successive retained positions. Let e_i(a,b) be 1 when this merged gap lies between retained positions a<b, and 0 otherwise.

After replacement, their positive difference is exactly

    d'_ab = (b_b-b_a) - sum_i e_i(a,b)(L_i-ell_i).

For two different ordered index pairs a<b and c<d, a collision is therefore equivalent to the explicit affine hyperplane equation

    sum_i [e_i(a,b)-e_i(c,d)] ell_i
      = (b_d-b_c) - (b_b-b_a)
        + sum_i [e_i(a,b)-e_i(c,d)] L_i.

Every coefficient is -1, 0, or 1. Legality means avoiding all these hyperplanes in the integer box 1<=ell_i<=L_i. The proposed inequality asks for an avoiding integer point also satisfying

    sum ell_i <= r^2 + C_eta q^(1+eta) + S(T) - 2rv/n.

At the original point ell_i=L_i, all the hyperplanes are avoided because the source is Sidon. The unproved content is the existence of an avoiding point within the much smaller residual-length budget. The perfect-difference identity and flat Fourier spectrum have not yet supplied a bound guaranteeing such a point.

## 5. Conditional deduction of a near-square ruler for every retained cardinality

Suppose the displayed finite inequality holds. For its minimizing legal configuration, write R for its attained value and k=q+1-r. The circumference identity gives

    W = v - 2rv/(q+1) + R.

A direct algebraic identity is

    v - 2rv/(q+1) - k^2
      = -q + 2r - 2r/(q+1) - r^2.

Since r<=q/2, this is at most -r^2. Hence

    W <= k^2 + R-r^2 <= k^2 + C_eta q^(1+eta).

The resulting k-mark integer Sidon ruler has span at most W-1, since the untouched outer gap has positive integer length. Translation therefore places it in a positive integer interval of length at most W. Thus, uniformly for q/2+1<=k<=q+1, the unproved finite estimate would produce k marks in an interval of length

    k^2 + O_eta(q^(1+eta)).

## 6. Why this would give every N, without a prime-gap conjecture

It is enough to consider 0<eta<1. Given a large integer N, put x=sqrt(N) and choose the smallest power of two q>=x. Then q<2x except at an exact endpoint, where q=x. Choose a constant K_eta larger than C_eta*2^(1+eta)+2, and put

    k = floor(x - K_eta x^eta).

If k>=q/2+1, take r=q+1-k. The preceding construction gives interval length at most

    k^2 + C_eta q^(1+eta)
      <= (x-K_eta x^eta)^2
           + C_eta*2^(1+eta) x^(1+eta)
      <= x^2 = N

for all sufficiently large x, since eta<1 and the negative term of order x^(1+eta) dominates x^(2eta).

If k<q/2+1, use a Singer set of order p=q/2 instead. It has p+1 gaps totaling p^2+p+1, so its largest gap has length at least p+1. Cutting there produces p+1 marks of span at most p^2. Removing an endpoint leaves p marks of span at most p^2-1, which translate into [1,p^2]. Because p<=x and our desired integer k is at most p, selecting k of these marks fits inside [1,N]. No location of a prime near x is used.

Consequently,

    h(N) >= sqrt(N) - O_eta(N^(eta/2)).

Choosing eta=2epsilon for 0<epsilon<1/2 gives the requested lower half for every positive epsilon (larger epsilon follows from any smaller one). This is a conditional implication, not a proof of the finite inequality or of Erdős 30.

## Assessment

The precise extra property needed is controlled collision repair after well-chosen punctures of an affine Singer set. The first-order amount of removable length is proved by averaging. The pointwise hyperplane exclusions are exact. The missing result is a uniform upper bound on their minimum legal residual-length budget. This formulation avoids both invalid principles already refuted: it does not use local unit-gap minimality as a certificate, and it does not insist that one fixed placement contract to an exact optimum.
