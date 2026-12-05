# Residue-profile graft budgets and a near-quadratic transfer for cubic-bounded prefixes

Written mathematical theorem, not a new Lean certificate. This is a quantitative improvement to RankLossPrefixGraft.md for prefixes of moderate diameter. It does not duplicate the numerical frontier or prove the open root.

## Exact profile theorem

Let P be an m-point nonnegative integer B3 set (m>=1) with maximum M, and let T=(a_i) be any finite or infinite strictly increasing nonnegative integer B3 input. Fix any modulus q>=2 and a residue t missed by P. For r in Z/qZ define
- n_r = number of old singleton values of residue r;
- b_r = number of old unordered pair multisets (repetitions allowed) with sum of residue r.

Write B=m(m+1)/2 and define the exact profile costs
    E = sum_r choose(n_r,2),
    F = b_(2t),
    G = sum_r choose(b_r,2),
    H = sum_r n_r b_(r+t).
Then set
    R=2(E+F), L=6R+1, Q=qL, K=2G+3H.
There exist at most K deletions of input indices and offsets 0<=r_i<=R on the remaining indices j_i, such that P followed by
    C+Q a_(j_i)+q r_i
is B3, where C is the first integer >3M in residue t. In particular j_i<=i+K, and an input bound a_i<=D i^3 transfers to
    b_i <= 3M+q(R+1)+QD(i+K)^3.
For infinite input the eventual limsup cubic price is at most Q times the input price. The result remains valid when R=0, in which case L=1.

Proof. The signed-record uniqueness and shared-vertex uniqueness in RankLossPrefixGraft.md apply without change: fixed oriented cardinalities and signed value determine a reduced record on at most three slots; on four slots they determine it if one specified signed vertex is given. Compare two representations by moving negative terms across; in the four-slot case cancel the shared vertex and apply B3 to the remaining three-term equality.

For any collision of padded length-three multisets, cancel all common new terms and pad with a fixed old element. Old-only versus mixed is impossible since C>3M; both-new is impossible by |L times the raw triple-sum difference|<=3R<L. Three-new versus two-new is impossible because t is missed by P. All remaining mixed collisions have oriented numbers of new terms (1,1), (2,1), (2,2) or (3,1). For a fixed old-data context, the raw reduced signed value z must satisfy
    |Qz-(sum O' - sum O + (l-k)C)|<=3qR.
The interval contains at most one integer z (length 6R/L<1).

The extra improvement is to count ONLY contexts whose old data pass the necessary congruence. For (1,1), the two distinct old pair multisets must have equal residue, so there are exactly G unordered old-data choices. Orient each once and delete the at most two indices in the corresponding unique raw record. Identical old pairs cannot cause a collision by the no-carry argument. For (2,1), an old singleton of residue r on the two-new side requires an old pair of residue r+t on the one-new side. There are H such contexts, each of which requires deleting at most three indices. This gives K even for infinite input.

For (2,2), old singletons must have equal residue; if identical, no-carry and B2 settle the case, leaving E unordered choices. For (3,1), the old pair on the one-new side must have residue 2t, leaving F choices. Each context has at most two reduced records containing the currently placed index (one per sign), and the trial offset enters the equality with a nonzero coefficient. Hence no more than 2(E+F)=R offsets are forbidden; one of R+1 trials succeeds. Induction on retained indices proves the assertion. The height and rank bounds follow immediately. No assumption of modular B3 is made for P or T.

## Simultaneous optimization by prime averaging

Suppose m>=2. Let S be the primes in (2m,4m], s=|S|>0, and e=floor(log(2M)/log(2m)). Every nonzero integer difference of old singletons or old pair sums has magnitude <=2M, and is divisible by at most e primes in S. (The pair sums are all distinct by B2, itself implied by B3.) Thus
    sum_(q in S) E(q) <= e choose(m,2),
    sum_(q in S) G(q) <= e choose(B,2).
Choose a prime q minimizing E(q)+G(q)/m^2. Its value is at most
    U=(e/s)[choose(m,2)+choose(B,2)/m^2].
For this q, E<=U and G<=m^2 U simultaneously.

There are at least q-m missing residues. As q is odd, multiplication by 2 is bijective; summing F(t) over all tags gives B. Summing H(t) over all tags gives mB. Over the missing tags choose t minimizing F(t)+H(t)/m. Its value is at most V=2B/(q-m). Therefore F<=V and H<=mV simultaneously. We obtain
    Q <= 4m[12(U+V)+1],
    K <= 2m^2 U+3mV.
The standard prime number theorem implies s is bounded below by a positive constant times m/log(2m) for all sufficiently large m (and finitely many small cases are covered by Bertrand's postulate). Since e<=log(2M)/log(2m), and V=O(m), this proves
    Q=O(m^2(1+log(2M))),
    K=O(m^3(1+log(2M))).
All implied constants are absolute. The older universal O(m^3) dilation, O(m^4) deletion bound still holds independently of M; choose the better method. For any fixed cubic price D0 and prescribed prefix M<=D0 m^3, the new simultaneous costs are O_D0(m^2 log(2m)) and O_D0(m^3 log(2m)). This is a genuine near-quadratic improvement of the previous cubic dilation and quartic loss, not a claim that a density-preserving iteration now works. The prime averaging concerns the actual old integer differences, not a random-residue heuristic.

## When the residue profile is bounded, the logarithm disappears

If a modulus 2m<q<=4m has max_r n_r<=J, then E<=m(J-1)/2 and b_r<=Jm (count ordered pairs as an upper bound). Hence F<=Jm, G<=BJm/2, H<=Jm^2 for any missing tag. The exact theorem now yields Q=O(Jm^2), K=O(Jm^3). For a family of prefixes with bounded J this is quadratic dilation without a logarithm. The unrestricted root does not assert the existence of such a modulus.

## Diameter-independent limitation of this specific profile method

For even m>=4, put L0=lcm(1,...,m^3). Construct m old entries, with residues 0,1,...,m/2-1 for the first half and residue 0 for the second half modulo L0, taking each entry strictly greater than three times its predecessor (and starting at 0). Arbitrarily large representatives exist. This is B3 by separating triples with different multiplicities of the largest entry and inducting (pad shorter sums by an old element).

For q<=m/2 there is no missing tag. For m/2<q<=m^3 the second half lies in a common residue, so E>=choose(m/2,2). Every admissible Q=q[12(E+F)+1] is then Omega(m^3). For q>m^3 the trivial bound Q>=q suffices. Thus the cubic exponent is unavoidable for this exact single-tag profile budget if diameter is completely unrestricted. This is not a lower bound for all grafting methods or for their actual optimal offsets.

## Independent regression and scope

verify_residue_profile_graft.mjs at 55ba27abb0143f355e0e8faef7fab3ca498ae04d was executed with exact BigInt arithmetic. 500 instances, 1,736,328 short-record checks, 1,148 deletions, 2,792 retained input terms, 2,818 direct full-triple trial checks, 25 nonzero offsets. Included planted four-slot collisions and two distinct modulus choices for each random instance. Every final row passed direct unordered triple-sum uniqueness. This verifies finite instances, not the asymptotic prime averaging or the entire theorem in Lean.

Branch tip at start: 91a5c2082906b84a88577a573c9caad46acfdd10. The latest worker STATE, 101 intervening commits since c892772, existing rank-loss graft, diameter-independent prefix, marked shell recurrence, stationary tangents, Sidon countermodel, and scattered digit information were inspected. Existing checked generic components PrefixForbiddenContexts.exists_offset, PrefixMarkedOffset.unique_choice, and PrefixOffsetBudget.unique_raw/unique_offset/available have local Lean 4.33.1 receipts with only allowed axioms. The new residue profile count, deletion budget and prime averaging are written proofs only. Local runtime has no Lean installation. The rank-12 parts 15-21 receipt is a partial kernel replay, not the composed global bound.

Original hosted depth-15 run 47496292885 has all four jobs and tally successful; all four complete range receipts read again, source and binary pins match, and 33,608,892 local opening visits plus 1,420,726,015 + 1,520,066,998 + 952,479,364 + 1,508,493,540 hosted visits gives 5,435,374,809 with contiguous seed coverage [0,38690). Independent strict replay receipt gives 2,884,997,469 visits and zero terminal rows. The positive witness has a pinned upstream Lean receipt; the numerical exhaustive lower bound is not promoted to a kernel theorem. No duplicate enumeration was run.

The official root page and desk brief still show open with zero active desk agents. The latest other-agent results establish upper bound (27/2)^(1/3) and verified capacity lemmas but no root proof; upstream PR search found reductions and the pairwise variant, no exact-root submission. No additional lease was taken.

Remaining gap: the new costs still grow with prefix cardinality, even on bounded-price prefixes. No unconditional unboundedness of d_n or genuine infinite counterexample follows. In particular a finite graft argument with growing Q does not establish a density-preserving iteration. No publication claimed.
