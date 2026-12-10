# Exact closure of same-axis horizontal deletion repairs

Written mathematics with exact finite replay. The unrestricted density question remains open.

## Literal compression, all nonnegative prices

Fix a crossing direction i of an actual square-free Q_n graph G, K=2^(n-1), and the projected double-present and double-absent horizontal graphs L and Z. At each step select any crossing mask T, and delete exactly one of the two horizontal copies of each edge of the current L[T], leaving every other horizontal edge fixed. This always gives a square-free graph. Call this a literal repair. The raw score is Phi=e-mu*empty, mu>=0 fixed.

In any finite same-axis repair trajectory, horizontal copies only disappear; each projected deletion occurs at most once. Z remains unchanged, because a projected double edge becomes a singleton, never double-absent. Let D be the union of the projected deletions and T_f the final crossing mask. The final double-present graph is L_0 minus D, so L_0[T_f] is a subset of D. Restore the original horizontal copy on every projected edge in D minus L_0[T_f]. The resulting graph is the one-step literal repair of G with mask T_f and the final deletion labels restricted to L_0[T_f]. It is square-free: in either horizontal layer it is a subgraph of the original, and in a mixed square only an original double edge with both sites selected requires a deletion. Each restored edge increases Phi by at least one (adding edges cannot increase the empty-square count).

Consequently the best one-step literal score from G dominates the score of every finite same-axis trajectory, by at least the number of redundant projected deletions. In particular a literal-row-optimal graph stays literal-row-optimal after any neutral repair, and no neutral trajectory from it has a redundant deletion. This does not permit arbitrary changes of axis. At zero price it also recovers compression of any neutral sequence of same-axis double-edge deletions.

## Exact priced cut compression and nested supports

Use the additive singleton networks of priced_bounded_conflict_degree.md and priced_optimal_cut_lattice.md. Let m=n-1, mu=4 lambda/m, 0<=lambda<=1/4. A phase is a bit for each transverse axis. At a conflict l delete in horizontal layer parity(lower site of l) xor phase(axis(l)). With matching conflicts this removes no adjacent/triple or opposite-pair vulnerable face; the exact horizontal vacancy increase is the sum of singleton charges s_l^a of the deleted copies. Write c_l=1+mu*s_l^a for a fixed phase, or c_l=1+mu*(s_l^0+s_l^1)/2 for the fair phase average. In each network the cost of mask T is
    B(T)=K-|T|+mu*z(T)+sum_{l in L[T]} c_l,
where z(T) counts mixed vacancies (Z edges with neither endpoint selected). At these prices the union of conflicts of all minimum masks is a matching. The proof in priced_optimal_cut_lattice.md applies to fixed phase and fair charges.

When a repair deletes conflict copies D_t, the new L is the old L minus D_t, Z is unchanged, and every singleton charge on a surviving double edge weakly increases. Indeed every singleton face retaining that physical edge before the deletions still retains it, and remains singleton after them. Thus every surviving forward capacity weakly increases (for a fixed phase, or for the fair network). The terminal and reverse capacities are unchanged.

### A fixed phase, including nonneutral input

Take any trajectory of matching-conflict repairs using the same phase, and let Gamma be the total literal raw score gain. At stage t let T_t be the mask before repair, T_{t+1} the new mask, D_t=L_t[T_{t+1}], and c_t its forward capacities. The exact gain is
    Gamma_t = B_t(T_t)-B_t(T_{t+1}).
Since T_{t+1} is independent after the deletion and Z stays fixed, B_{t+1}(T_{t+1})=B_t(T_{t+1})-sum_{l in D_t}c_t(l). Telescoping gives
    B_f(T_f)=B_0(T_0)-Gamma-sum_t sum_{l in D_t} c_t(l).
Put C=L_0[T_f] subset D=union D_t, and let F_0=min B_0. Then the exact debt identity is
    B_0(T_0)-F_0-Gamma =
      (B_0(T_f)-F_0)
      + sum_{l in D minus C} c_0(l)
      + sum_t sum_{l in D_t} (c_t(l)-c_0(l)).
All terms on the right are nonnegative. In particular the total gain cannot exceed the initial best fixed-phase gain. If the first repair takes a minimum mask (which has matching conflicts) and all later gains are nonnegative, all later gains are zero, C=D, T_f is a minimum mask of the original network, and all capacities of subsequently deleted edges are unchanged from their original values. This is stronger than mere row idempotence: the whole accumulated deletion set is one original optimal conflict set.

Every subsequent fixed-phase minimum can be appended to such a trajectory. Thus the union of all reachable minimum conflict sets, even across a branching family of sequences after an initial optimal repair, is contained in the original common matching P_0, with already deleted edges excluded on each branch. No cross-network flow-envelope assumption is needed for these actual same-axis deletion trajectories. The formula also quantifies redundant deletions, later charge increases and the original cut deficit for a near-optimal trajectory. It does not bound the number of different axes affected by a sweep.

### Changing fair-optimal phases at literal-row-optimal inputs

Suppose G is literal-row-optimal (in particular any global priced optimizer is such). Its current independent mask is a minimum in every phase network: a strictly smaller minimum would be matching and its phase deletion would be a strictly improving literal repair. By averaging, the fair minimum is the same, and every fair minimum mask also minimizes every phase. For a fair-optimal mask, its repair under ANY phase is literal neutral, and its singleton cost equals the fair charge sum. Literal compression above proves that the resulting graph is itself literal-row-optimal. Hence these facts iterate with possibly different phases.

Use the debt identity with the fair capacities, now with Gamma=0 and initial gap zero. Its derivation is unchanged, because every stage's chosen phase cost equals the fair cost at its mask. Thus all accumulated deletions are exactly the conflicts of a single initial fair-minimum cut. Their union on every branch is a matching; across branches every later fair-optimal conflict belongs to the original common matching P_0. This includes changing phase vectors, not only a single deterministic network.

At positive price, no surviving capacity of a subsequently deleted edge increased. In particular two initially retained opposite horizontal edges cannot both disappear during such a trajectory if their initial face contained just those two edges: the first deletion would produce a new singleton incidence on the second, which is still a double-present projected edge until its own deletion. This would strictly increase its fair capacity. Hence not even a succession of different neutral phases generates this opposite-pair vacancy mechanism. This is an exact same-axis closure result, not the false edit-only stability claim for arbitrary changing networks. The positive-price path obstruction changes L in both directions, so it does not contradict this result.

## Scope and replay

This theorem isolates which cross-network instability can actually occur in a sequence of neutral same-axis repairs. It does not make the analogous claim when the crossing axis changes (horizontal additions or changes of projected Z can then occur). The global sweep and CofinalSparseWitnesses remain unresolved.

The finite replay exhausts all 15 Q2 and 2,902 Q3 square-free graphs, and samples 20 deterministic Q4 graphs. It enumerates every fixed-phase cut at lambda=0,1/8,1/4, performs optimal first and second literal repairs (at most four minimum masks per step in Q4), checks exact score gains and the compression identity, capacity monotonicity, and nested support. On Q2/Q3 it independently enumerates literal repairs (with early exit upon a strict gain) to identify row-optimal inputs, then checks every fair minimum and first phase and every second fair minimum with a different second phase. All replay arithmetic is exact integer/bit-mask arithmetic. This is not an unrestricted finite exhaustion of Q4, or a new Lean theorem.

Output: {"schema":1,"graphs":{"2":15,"3":2902,"4":20},"fixed_networks":26448,"fixed_first_repairs":56017,"fixed_second_cuts":138299,"fixed_compressions":138299,"positive_first_gains":22956,"positive_second_deletions":43722,"literal_candidates":252183,"row_optimal_networks":3333,"fair_first_repairs":40008,"fair_second_cuts":128424,"fair_compressions":128424,"nonempty_initial_support":1728,"strict_capacity_increases":1538,"retained_capacity_equalities":47610}
