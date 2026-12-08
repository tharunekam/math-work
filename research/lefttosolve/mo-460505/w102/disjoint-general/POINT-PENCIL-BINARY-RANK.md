# Point-pencil moments, binary rank at 133, and improved binary distance

Scope: unrestricted three-point-line branch of MO 460505. No translation or representation hypothesis. Use v,m,s,t,r,p as in PLANE-INCIDENCE-LATTICE.md (1d980f958cac9817d1c924453697ab4833af0f9a). In particular t=(v-3)/(m-3), p=rt/s. Let S be the support of a nonzero binary plane-null labeling, w=|S|, and fix x in S. Write a_x for the number of full support lines through x. The earlier local line-lattice argument gives w>=t+3 and |Q intersect S|<=w-t+1 for each plane Q. This note replaces the earlier weight-94 and weight-96 restrictions by a stronger point-pencil argument.

## Exact point moments

For each plane Q through x put j_Q=|Q intersect S|-1. Each j_Q is a positive odd integer, at most H=w-t. There are p terms, and

    sum j_Q = t(w-1),
    sum j_Q(j_Q-1) = (w-1)(w-2)+2(t-1)a_x.       (1)

The first counts each other support point in the t planes on its line with x. For the second, count ordered pairs of distinct other support points y,z: a noncollinear triple x,y,z belongs to exactly its generated plane, because every plane is closed and all have size m. A collinear triple belongs to t planes, and there are exactly 2a_x such ordered pairs. This proves (1) without a cap assumption.

Since j(j-1)<=H(j-1) for 1<=j<=H, necessarily

    (w-1)(w-2)+2(t-1)a_x <= (w-t)[t(w-1)-p].    (2)

More generally the same argument holds for any plane-null labeling in characteristic different from three, since the support bound holds there and every plane through a nonzero point has another nonzero point. Oddness of j is needed only for the congruences below.

## Binary rank obstruction

For odd j, j(j-1) == j-1 (mod 4), and j(j-1) == 3(j-1) (mod 8), by factoring the differences as (j-1)^2 and (j-1)(j-3). Equations (1) imply

    (w-1)(w-2)+2(t-1)a_x == t(w-1)-p (mod 4),   (3)
    (w-1)(w-2)+2(t-1)a_x == 3[t(w-1)-p] (mod 8). (4)

When t and p are odd, summing every plane equation gives w even (each point occurs p times). Then (3), since 4 divides 2(t-1), implies p==t (mod 4): the product (w-1)(t-w+2) is congruent to t both for w==0 and w==2 modulo four.

Consequently, if t,p are odd but incongruent modulo four, the binary plane incidence matrix has full point row rank. This conclusion needs neither the earlier support bound nor the integral line lattice. At (v,m,t,p)=(133,13,13,143) it applies because 13==1 and 143==3 modulo four. Combining with the previously proved integral Smith restriction G = Z/13 direct_sum (Z/2)^a shows a=0: if a>0 the quotient admits a nonzero homomorphism to F2, yielding a binary plane-null labeling. Thus the integral plane incidence quotient at these parameters is **exactly Z/13** for any hypothetical witness. Equivalently the plane columns span the lattice of vectors with coordinate sum divisible by 13. This is an unrestricted necessary theorem, not a classification of the separately owned direction design.

## Distance at 2187 points

Here (t,p)=(91,7651), p odd. By the earlier bound and parity, weights below 100 could only be 94,96,98. The two sides of (2) with a_x=0 are respectively (8556,2436), (8930,4970), (9312,8232). All contradict (2), even before accounting for any full lines. Hence binary minimum nonzero support is at least 100. At any even weight, (4) further gives a_x odd iff w is divisible by four, since 2(t-1)==4 modulo eight and its remaining right-minus-left residue is 4 for w==0,4 modulo eight and zero for w==2,6. This holds for every x in S. In particular, at weight 100 every support point lies on an odd number of full support lines. Bound (2) gives a_x<=14, so a_x is one of 1,3,5,7,9,11,13. In particular the number of full lines is even and at least 34, since 3 times that number equals sum a_x.

At w=100, H=9 and D=sum(j_Q-1)=1358. For N the number of ten-support planes through x, all other j_Q<=7, so

    9702+180a_x <= 7D+16N.

Thus N>=ceil((196+180a_x)/16)>=24. Every weight-100 support point belongs to at least 24 ten-support planes, and the total number of these planes is at least 240. More precisely, let n_i count the planes with j_Q=2i+1 for i=0,1,2,3,4. The exact histogram equations are

    sum n_i=7651,
    n_1+2n_2+3n_3+4n_4=679,
    3n_1+10n_2+21n_3+36n_4=4851+90a_x.

Elimination gives n_2+3n_3+6n_4=(2814+90a_x)/4. A finite integer enumeration of these necessary equations is provided separately. Feasible histograms are not designs. A full support line can lie in at most one ten-support plane: each of its 91 planes has at least one additional support point by parity, and the 97 support points off the line leave exactly six above that baseline. A ten-support plane consumes all six.

These deductions establish full binary plane rank at 133 and sharpen binary distance and minimum-weight structure at 2187. They do not establish the actual existence of either parameter set or of a nonzero binary nullspace at 2187. No Lean acceptance or root result is claimed. No constructive search range is reassigned.
