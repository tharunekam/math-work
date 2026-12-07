# Marked-level contraction and run-sign obstruction

December 7, w57 generation 2. Written mathematics; not a Lean receipt. This is a strict fixed-cardinality deformation criterion in the consistent-label case of DIRECTION-RELATIONS.md, generalizing the marked-chain bending of RHOMBIC-SHEARS.md. It uses the actual original diameter chords, not a replacement minimizer with extra contacts.

## Setting

Let A be a finite global diameter minimizer of minimum separation 1 and diameter D>1. Let B be its unique diameter-spanning unit component, and use the previously proved componentwise translation to make every diametral pair internal to B, preserving the internal vectors and unit graph of B. All other intercomponent distances are then strictly between 1 and D. Write p(z)=o+sum_j z_j u_j for the sites of B, where z belongs to a finite subset of Z^r, each u_j is a unit vector, and each original unit edge changes its label by exactly ±e_j. This hypothesis holds when the signed direction labels sum to zero on every contact cycle, as in DIRECTION-RELATIONS.md. No discrete ambient lattice or linear independence in R^2 is required.

Let H be the original diameter endpoints in B (after internalization; the internal diameter pairs of B are unchanged). For each coordinate j, mark the distinct levels M_j={z_j:p(z) in H}. Each coordinate has a finite interval of integer levels containing all the labels of B.

We can replace each linear term i u_j by a unit-step polygonal chain U_j(i), simultaneously in all coordinates. Any original contact in B remains exactly unit length. If the chains converge to the original linear chains as the deformation parameter tends to zero, the finite strict slack of all other pairs allows us to keep every original noncontact at distance >=1 and every original nondiametral pair at distance <D. Outside B the sites stay fixed. Distinct sites remain distinct. Thus shortening all original internal diameter chords by arbitrarily small such motions is impossible for a global optimizer.

## 1. A directional crowding test

For consecutive marks a<b of coordinate j, call the gap rigid if b-a=1. Let c_j(z,z') be the signed count of rigid gaps in the interval between marked endpoint levels z_j and z'_j, with sign chosen for displacement from z to z'. Define the rigid contribution e(z,z')=sum_j c_j(z,z')u_j and w=p(z')-p(z).

For 0<lambda<1 sufficiently close to 1, leave all rigid gaps straight. Across every gap of length k>=2 use k unit steps with resultant lambda*k*u_j: k-2 straight steps and two symmetric steps at angles +/- arccos(1-k(1-lambda)/2). Extend both unmarked tails by straight steps. Start at a fixed marked level and translate the chain so the position at that level converges to its original position. This gives w_new=lambda*w+(1-lambda)*e for each old diameter chord. The derivative of its squared norm with respect to t=1-lambda at t=0 is 2(w dot e-D^2).

Consequently every such global optimizer has a diameter chord with
    w dot e >= D^2.
Indeed if all these dot products were strictly smaller than D^2, all the finitely many chords would strictly shorten for small positive t. In particular for that chord sum_j |c_j(z,z')| >= D, by Cauchy and the triangle inequality. The bound concerns the single chord's own marked-level intervals, not the total number of endpoints in the configuration. The cruder bound sum_j (|M_j|-1)>=D follows. Equality of first derivatives is not a shortening certificate: the second derivative is 2|e-w|^2>=0.

## 2. A transverse contraction test even with rigid gaps

Partition each M_j into maximal consecutive runs of integers. Call a run active when its length is at least two. Choose one sign sigma_{j,C} in {-1,+1} independently for every active run C. At a mark i define h_j(i)=0 for a singleton run, and otherwise
    h_j(i)=(sigma_{j,C}/2)*(-1)^(i-min C).
In particular all offsets lie in [-1/2,1/2] and across a one-step marked gap their difference is exactly +/-1.

For theta>0 small prescribe the marked positions
    U_j(i)=i*cos(theta)*u_j + h_j(i)*sin(theta)*J u_j,
where J is rotation by pi/2. These can be interpolated by unit-step chains on every integer level, converging to the original chains as theta->0:

* Across k=1 the prescribed displacement has squared norm cos(theta)^2+sin(theta)^2=1.
* Across a gap k>=2 the prescribed displacement V has squared norm k^2*cos(theta)^2+(h_j(b)-h_j(a))^2*sin(theta)^2 <= k^2, because the absolute offset difference is <=1. Also |V| tends to k. For all sufficiently small theta it is nonzero and |V|>=k-2. Set v=V/|V|. Use k-2 unit steps v and two unit steps at symmetric angles +/- arccos((|V|-(k-2))/2) about v. Their resultant is V, and each step tends to u_j. The finitely many gaps allow one common sufficiently small theta.
* Extend beyond the smallest and largest marks by straight unit steps. For a coordinate with one marked level this procedure is just two straight tails; no gap is required.

For any old diameter chord w define
    E_w(sigma)=sum_j (h_j(z'_j)-h_j(z_j))*J u_j .
Then w_new=cos(theta)*w+sin(theta)*E_w exactly. In particular |E_w|<=r. Suppose that D>r and the sign choices obey
    w dot E_w(sigma) <= 0  for every old diameter chord.
For 0<theta<pi/2 the squared distance satisfies
    |w_new|^2
      = D^2 cos(theta)^2 + 2 cos(theta) sin(theta) (w dot E_w)
        + |E_w|^2 sin(theta)^2
      <= D^2 - (D^2-r^2) sin(theta)^2 < D^2.
This includes the zero first-derivative cases. By the setting above, the resulting finite configuration has the same cardinality, minimum separation exactly 1 (all old contacts survive), and strictly smaller diameter. Hence for a global optimizer in this consistent-label class with D>r, the finite run-sign system must be UNSATISFIABLE.

The same construction works with D>max_w |E_w| rather than D>r, if the sign assignment in question is already given. A simple bound uses only coordinates where the two endpoint offsets can differ, omitting all singleton-singleton and same-parity same-run pairs.

## 3. Checkable sufficient conditions for improvement

For each oriented diameter pair the sign constraint is a homogeneous linear inequality in finitely many binary variables. Its coefficients are explicit dot products of w with J u_j multiplied by 0, +/-1/2, or +/-1; equal run variables are collected. Reversing a chord reverses both w and E_w, so its inequality is independent of orientation.

If each nonzero row has a private variable with coefficient absolute value at least the sum of all other coefficient absolute values in that row, the sign system is satisfiable: choose each private variable opposite the sign of its coefficient and choose every remaining variable arbitrarily. Private means it appears in no other nonzero row, so there is no collision among the chosen signs. All rows are nonpositive, even at equality. In particular this works when the nonzero rows have disjoint variable supports. It also works without any private-variable test if all rows vanish, for example when on every diameter chord and every coordinate the marks are either both singleton or in the same run at the same parity. In that special case E_w=0 and D>1 suffices, without D>r.

For a row with at most two nonzero coefficients the prohibited sign assignments can be translated exactly into clauses of length at most two: for each assignment making its sum positive, forbid that assignment. If all rows have this sparsity, satisfiability is a finite 2-SAT test. For general rows it is a binary feasibility problem, not an assertion of automatic satisfiability. The tests can be applied to the diameter chords alone, but the actual deformation interpolates every integer level, so all original contacts and finite slacks are respected.

## Scope

The crowding test is a first-order necessary condition. The run-sign test is a second-order obstruction allowing transverse motions across marked one-step gaps, including cases not covered by a bound on the number of marks. Both use genuine global optimality via an explicit same-cardinality competitor. Neither proves that arbitrary contact cycles have consistent direction labels, that r<D, nor that the run-sign system is always feasible. The regular odd-ring examples remain a warning against asserting universal local descent. No exact unit triangle or unrestricted root theorem follows from these conditions alone. This note is unformalized and makes no new pinned Lean claim.
