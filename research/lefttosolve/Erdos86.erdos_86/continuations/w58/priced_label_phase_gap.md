# Macroscopic fixed-mask obstruction to component-constrained deletion phases

Written mathematics and exact integer replay, not a kernel certificate or an extremal construction. This resolves the question raised by priced_unrestricted_label_cut.md: the absence of strict improvements in its sample does not extend to all square-free inputs. In fact the constrained phase bound can lose a constant fraction of crossing-site units at fixed normalized vacancy price.

## Construction

Let d>=0, b>=1, n=d+b+2. Write cube coordinates as (u,v,k,i), with u in Q_d, v in Q_b and k,i bits. Use i as the replacement axis. In each i-layer put in exactly those k-edges for which v has even parity, independently of u. In layer i=0 put no other horizontal edges. In layer i=1 put in, for every outer v-edge of direction j, exactly the copy at k equal to the parity of all v-coordinates other than j; no u-edges are present. The k-edges form the double-horizontal graph L, a matching of size M=2^(d+b-1)=2^(n-3), on K=2^(n-1) crossing sites.

The frozen layers are square-free. In a k,v_j face there is exactly one retained k-edge (v parity changes); in a v_j,v_l face in layer 1 at fixed k each direction has exactly one retained side because the transverse flip reverses the prescribed parity. Any face with u has no u-edge. Layer 0 is a matching. Choose T0 to consist of every crossing site except the even-parity endpoint of each L edge, where parity is over all coordinates other than i. This is independent in L and its complement is independent in the site cube, hence it covers Z. The initial graph is square-free and has no mixed vacancy. It is **not** claimed to be a global extremizer.

## Exact label objective, including arbitrary masks

For any crossing mask T, take D=L[T] and delete one copy of each conflict. Let A be the subset of D deleted in layer 0; the others are deleted in layer 1. Identify L with the set of addresses (u,v) with even v. Let J_D be the graph on D joining addresses differing in exactly one u-coordinate. This is an induced subgraph of disjoint copies of Q_d. The exact newly empty horizontal count is

    H(D,A) = b |A| + |E(J_D)| - |partial_{J_D} A|.

For each k-edge deleted in layer 0 there are b distinct k,v_j squares which originally had just that k-edge; they become empty. In layer 1 those squares have an undeleted v_j-edge, hence never become empty. Each k,u_j square at even v originally contains two opposite k-edges in both layers. It becomes newly empty in exactly one layer if both conflicts are active and their deletion labels agree, and in neither otherwise. No other face can become newly empty, since all deleted edges are in axis k. This gives the identity, including for arbitrary T. Mixed vacancies are exactly z(T) as in the literal repair lemma.

In particular when b>=d, the all-layer-1 assignment minimizes H for every D: |partial A|<=d|A|. When b>d it is the unique minimizer, and its exact gain over any other assignment is b|A|-|partial A| >= (b-d)|A|. The previous opposite-pair phase constraints require cutting every edge of J_D, whether or not the cost of doing so exceeds the saved vacancy.

For T equal to all K sites, D=L, and J_D is a disjoint union of 2^(b-1) copies of Q_d. For d>=1 the constrained phase minimum is bM/2, since each component must choose a bipartition and each bipartition is balanced. The unrestricted minimum is min(b,d)M/2. Indeed on one component, replacing A by its complement cannot increase cost if |A|>2^(d-1); then the boundary bound gives H >= d 2^(d-1)+(b-d)|A| >= min(b,d)2^(d-1). A parity class attains b 2^(d-1) and the empty set attains d 2^(d-1). For d=0 there is no constraint, both minima zero. For b>d>=1 the exact gap is (b-d)M/2; it is positive already at n=5, d=1, b=2. At raw price mu=4 lambda/(n-1), the gap divided by K is lambda(b-d)/(2(n-1)). Taking d=1 and b=n-3 yields limit lambda/2 for every fixed lambda>0. Thus a uniform o(K) raw-price error for restricting all labels to these components is false, even for a row that is already optimal under every allowed crossing and deletion repair.

## Why this does not solve the global row problem

For every T, the matching L gives |T|-|D| <= K-M: on the two sites of each L edge the contribution is at most one, and all isolated sites contribute at most one. T0 attains equality with D empty and no mixed vacancy; no horizontal deletion creates retained edges or removes an existing vacancy. Thus T0 is optimal for every nonnegative price over *all* these row repairs. The strict gap is for a fixed crossing mask, not for the optimized row price; the unrestricted-label cut is genuinely stronger but this example supplies no net positive-gain repair, no unrestricted vacancy-price bound and no claim about globally near-optimal graphs.

## Replay

The standalone replay builds actual labelled cube graphs by endpoint/axis indexing, checks every geometric square for full occupancy and counts newly empty horizontal and mixed squares. It exhausts all local label assignments on Q_d for d<=4 at the listed b values; by disjoint identical components this verifies full-mask minima without pretending to exhaust all global label combinations. Literal repairs include parity, constant, deterministic pseudorandom labels, partial crossing masks, the optimal T0, and all crossing masks in dimensions with at most eight sites. The counts are in priced_label_phase_gap_replay.json. No claim of exhaustive Q4/Q5 graph enumeration or kernel certification is made.
