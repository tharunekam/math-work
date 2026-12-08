# A uniform lower bound on the number of disjoint planes through an exterior point

**Theorem.** In the unrestricted finite balanced Lobachevsky incidence model, let k be the line size and m the plane size. Put n=(m-k)/(k-1) and s=n+1. For any plane P and any point x outside P, the number E of planes through x disjoint from P satisfies

    E >= min(n+2, 2k-1) >= min(k+3, 2k-1).

In particular there are at least five disjoint planes through each exterior point for k=3, at least seven for k=4, and at least k+3 for k>=5. These are necessary bounds, not a construction or resolution of MO 460505.

## Predecessor and notation

Use the positive E theorem at 057c5e51f223cdcb259c1a2bff00072b2b2ba98a and the incidence count in DISJOINT-PLANES-TO-100000.md. The hypotheses give k>=3, n>=k+1, t=(v-k)/(m-k) an integer with t>=s, r=1+nt lines through a point, m=(k-1)n+k, and

    E=t(1+nt)/s-ms/k-m(t-s).

There are r-m lines through x disjoint from P: each of the m points of P determines a distinct line through x and accounts for all lines through x meeting P. Any two distinct planes intersect in at most one line, since three noncollinear common points generate both. Every line is contained in t planes, and those planes partition the points off that line.

## Multiplicities in the exterior pencil

Suppose for contradiction that 1<=E<=s and E<=2k-2. For each of the r-m lines L through x disjoint from P, write e_L for the number of planes on L disjoint from P. Their remaining t-e_L planes intersect P in either one point or a line of k points, partitioning P into those nonempty intersections. Hence

    e_L == t-m (mod k-1),     0<=e_L<=E.

Choose a disjoint plane Q through x, which exists by the predecessor. Its s lines through x have e_L>=1. Any other disjoint plane through x contains at most one of those s lines. Thus

    sum_{L through x in Q}(e_L-1) <= E-1 < s.

Consequently at least one of these lines has e_L=1. The congruence holds on every disjoint line through x, so all have e_L==1 mod (k-1), and none can have e_L=0. Under E<=2k-2 they have e_L=1 or k.

There is at most one line with e_L=k. Indeed two such lines would each be on k disjoint planes through x. The two families would have at most one plane in common, since two distinct lines through x generate a unique plane. Their union would contain at least 2k-1 planes, contradicting E<=2k-2.

Let Z count these exceptional lines. Then Z=0 or 1. Double counting incidences of disjoint planes through x with their lines gives

    E s = (r-m)+(k-1)Z,
    n(t-k+1-E) = E+k-1-(k-1)Z.

## Elimination of Z=0

The right side is E+k-1, strictly positive and at most n+k<2n. Therefore it equals n. It follows that E=n-k+1=s-k and t=k+E=s. But direct substitution in the predecessor count gives E=n(s-k)/k. Since s-k>0 this would force n=k, contrary to n>=k+1.

## Elimination of Z=1

Now n divides E and 1<=E<=n+1, so E=n. The incidence equality gives t=n+k. In particular k+1<=n<=2k-2. Substitute t=n+k into the predecessor count and subtract n:

    k(n+1)(E-n)
      = n^3 -(k-1)^2(k-2)n^2
        -(k^3-3k^2+4k-1)n - k(k-1)^2.

For k>=3, (k-1)^2(k-2)>=2k-2, because (k-1)(k-2)>=2. The cubic and quadratic terms therefore sum to a nonpositive number. The linear coefficient inside the parentheses is k(k-1)(k-2)+2k-1>0, and the constant is strictly negative. The right side is strictly negative, contradicting E=n.

This exhausts the assumed range E<=min(s,2k-2), yielding the theorem. The result also gives an unconditional upper bound on how sparse the disjoint-plane pencil can be; no translation action or representability enters the argument. The only nonlocal input beyond elementary incidence counts is the already published positive-E theorem. No Lean kernel acceptance is claimed for this new argument.
