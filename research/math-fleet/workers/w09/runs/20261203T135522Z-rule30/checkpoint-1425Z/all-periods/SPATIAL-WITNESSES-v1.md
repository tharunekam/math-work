# An anchored spatial witness for Rule 30 Prize 1

Research note, 3 December 2026. The recurrence assertion at the end of the first section is open. These arguments supply finite implications and identify the exact place where an unbounded single-seed theorem is needed.

Write F for Rule 30, x_t=F^t δ for the single-seed row, and c(t)=x_t(0). All additions of bits below are in the field with two elements.

## Two actual rows sharing a spatial word

For m≥1, suppose two actual rows x_s and x_t agree at all sites in [−m+1,m] and disagree at −m. For each 0≤h<m the interval [−h,h] is in their agreement interval, so c(s+h)=c(t+h). At h=m, the bit at −m enters the output affinely with coefficient 1. Every other bit in the light cone agrees. Consequently c(s+m)≠c(t+m).

One way to see the left-edge coefficient is to set z=x_s and z'=x_t. After h steps the right boundary of the difference coming from site −m is at −m+h. Its two inputs at that boundary other than the left input agree as long as h<m, because their cones use only common initial bits. At the final step the right edge of the original window is +m, also common. Equivalently, the m-step local function has the form z(−m)+g(z(−m+1),…,z(m)), by induction on m.

Let D contain the m for which such a pair of actual rows exists, with either temporal order. The sufficient single-seed statement is that D is unbounded. No prescribed gap or phase between the two ages is required.

To prove sufficiency, let m_1<…<m_q belong to D and choose witnessing ages s_i,t_i. In the space of binary sequences let v_i(n)=c(s_i+n)+c(t_i+n). These vectors have their first nonzero entries at the distinct coordinates m_i. Restricted to columns m_1,…,m_q, their matrix has zeros below the diagonal and ones on the diagonal. Every v_i is a sum of two rows of the Hankel matrix. Its leading N-by-N block therefore has rank at least q for N=1+max_i{s_i,t_i,m_i}. An eventual (T,P)-periodic trace would give at most T+P distinct shifted traces and thus rank at most T+P for every N. Hence unbounded D proves the full prize. The known equivalence between unbounded Hankel rank and the prize is recorded in the sponsor's [catalog](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/equivalents/CATALOG.md). The distinct-valuation witness here is a sufficient condition on actual spatial rows.

There is also a direct word argument. Under eventual periodicity, the set of all one-sided time shifts of c is finite. Distinct members of this finite set have a bounded first disagreement index. Witnesses in D give two shifts with first disagreement exactly m. An equivalent elementary bound is m<T+P if such finite-shift witnesses exist under the hypothesized period and onset.

A separate sufficient condition uses a fixed east prefix. For r of length m, let B_m(r) be the number of different observed words x_t(−m),…,x_t(0) among times with x_t(1),…,x_t(m)=r. Distinct west words at the same r yield distinct future center words of length m+1, by applying the same argument at their nearest differing west bit (which can be the center). Thus the center factor count satisfies p_c(m+1)≥B_m(r). In particular unbounded max_r B_m(r) would suffice. In an eventually periodic sequence p_c(n)≤T+P for all n. The single spatial witness criterion above allows different east words and does not require large simultaneous branching at any one of them.

For Rule 90 from this seed every row is reflection symmetric, so D is empty. Its center is 0 after the initial 1, whereas the two-column aperiodicity phenomenon is known. An argument using only finite support, bilateral seed edges, or Jen's two-column result cannot establish unbounded D in general. Rule 30's lack of reflection symmetry does not itself prove unbounded D.

## Reading both ends of the first differing radius

Let A,B be any two rows agreeing everywhere on |j|<d for d≥1. Write Δ_j=A(j)+B(j), and let

    G_d = product over 0≤h<d of (1 + F^h(A)(d−1−h)).

Every factor uses the common original interval [−d+1,d−1]: the input cone for its h-th factor runs from d−1−2h to d−1. Then

    F^d(A)(0)+F^d(B)(0) = Δ_(−d) + G_d·Δ_(+d).

Only the extreme input cells can affect the difference at the first possible time. The path from −d to the origin is unique and uses the always-permutive left input at every step. The path from +d is also unique, and at its h-th edge the difference passes through the right input precisely when the local center at d−1−h is white. The gate bits are common to both rows. The two extreme paths have disjoint intermediate sites until their final step. At that final step Rule 30 is affine jointly in its left and right bits with the central bit fixed, which justifies adding the two terms also for d=1. This proves the identity independently of bits outside [−d,d].

The set D may therefore be enlarged to include each d at which two seed rows share their interior and have Δ_(−d)+G_d Δ_(+d)=1. Unboundedly many such radii would provide the same triangular Hankel certificate. For two-sided mismatches at radius d, a single black gate suffices. If the only extremal mismatch is east, all gates must be white.

There is a second application to the dyadic work. For each fixed a≥1 compare x_H and x_(4^a H), H=2^k. A first-radius witness with d<H proves a disagreement at age offset d in the corresponding length-H blocks. If the two center samples initially coincide and a first discrepancy is strictly nearer on the west, this witness needs only the initial rows and light-cone geometry. For any P=2^b u with u odd, choose a positive a with 4^a=1 mod u (any a if u=1) and k≥b. The ages then differ by a multiple of P. Establishing such witnesses for unbounded k for every a would disprove every eventual period. No scale law placing the witnesses in the actual seed rows has been proved.

No general rank conclusion follows from a small number of witnesses, and no finite radius test proves arbitrarily large first-disagreement depths.

## Two-sided reachability and the limits of a wall argument

A nonzero configuration with rightmost black site b has a unique preimage white sufficiently far to the right. Indeed solve the local equation successively for the input bit at j−1 from the output at j and the two known input bits at j,j+1. The preimage has rightmost black bit b−1. This constructs a two-sided-in-time orbit on the set of nonzero configurations with a rightmost black cell, and the rightmost site advances exactly one step per tick. Rowland uses this white-right-tail inverse in [Local Nested Structure in Rule 30](https://ericrowland.github.io/papers/Local_nested_structure_in_rule_30.pdf).

The extended single seed has no black center samples at negative times; its right edge is at j=t. At t=−1 its preimage consists of 1s at j≤−1 and 0s to the right. Iterating the right-to-left finite-state inverse on any spatially eventually periodic western tail gives another eventually periodic western tail, so each negative-time row has one. This supplies information only in the chronological past. Comparing x_t with x_(t+P) produces a center difference with a bounded interval of temporal support if periodicity is assumed. There is no general finite-support preservation for driving the eastern half. For instance, with a white initial east half, compare the identically-zero wall to a wall with just one initial 1 followed by all zeros. The former keeps site 1 white. In the latter it turns black on the first step and stays black, since with a zero western wall the updated first site is its old bit OR the second site. A one-tick wall difference has altered that eastern trace forever. The example compares two different inputs, not a time translate of one periodic tail.

Under assumed lag-P equality the first western discrepancy at depth d in x_t and x_(t+P) travels one step east per tick through the matching western prefix so long as the center wall keeps agreeing. It hits site −1 after exactly d−1 ticks. At that moment equality of the next center bit requires a white center and an eastern discrepancy. The first such masked eastern discrepancy is at exactly that time provided the wall agrees through t+d. Since d≤t+P from the leftmost seed edges, this recovers the known doubling-window consequence. The sponsor's [Rule30MaskedJen](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30MaskedJen.lean) already contains determine, window_jen, periodic_window and finitary_jen, so the interval bound is credited there. This necessary behavior is compatible with periodicity of the center alone.
