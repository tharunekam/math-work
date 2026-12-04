# Deterministic pattern-block packing and cross-scale intersection rigidity

2026-12-04. Written mathematical proof; not yet Lean-checked. Parent
Erdos77.erdos_77 remains open. This is a different splice from independent
sampling of deleted rows: it assigns arbitrary exact Ramsey avoiders
inside each group of identical extension patterns and checks ALL
crossing cliques, not just duplicate pairs or expected counts.

## 1. Exact finite packing theorem

Write R(a,b) for the two-color Ramsey number, and W(x,y)=R(x+1,y+1)-1
for nonnegative integers x,y. For x,y>=1 an avoider of order W(x,y)
with red/blue clique caps x,y exists by checked Ramsey attainment.
If either cap is zero, W=0 (R(1,b)=1 for b>=1), and omit that block.

Let C be an actual maximum-order (k,k)-avoider, k>=2, of order n=R(k,k)-1.
Delete h vertices, retain G on n-h vertices. A pattern P is a subset
of V(G), interpreted as the red neighbors of a new vertex. Let
P^R=P, P^B=V(G)\P. Write a_c(P) for the maximum size of a color-c
clique in G[P^c], with the empty clique allowed, and
a_c(J)=omega_c(G[induced on intersection_{i in J} P_i^c]).
The individual residual caps are
    u(P)=k-1-a_R(P), v(P)=k-1-a_B(P).
A feasible single-vertex pattern has u,v>=1. Every original deleted
vertex yields such a pattern by the checked ExtensionPatterns lemma.

Take any finite template two-color complete graph T with vertices
i=1,...,d; attach any feasible pattern P_i to each, repetitions allowed.
Choose positive integral caps x_i,y_i. For every nonempty red clique J
in T and every nonempty blue clique L in T require respectively

    a_R(J) + sum_{i in J} x_i <= k-1,                    (12)
    a_B(L) + sum_{i in L} y_i <= k-1.                    (13)

Then

    sum_i W(x_i,y_i) <= h.                              (14)

Proof: choose disjoint exact avoiders H_i of orders W(x_i,y_i) from
Ramsey attainment. Retain G. Color edges from G to every vertex of H_i
according to P_i, and all edges between H_i,H_j according to T_ij.
Consider any red clique in the result. If it meets no new block, G
already avoids K_k. Otherwise the set J of occupied blocks is a red
clique in T (singleton allowed). The old part of the clique is contained
in the simultaneous red-neighbor intersection, and contributes at most
a_R(J). Each occupied block contributes at most x_i. By (12) the total
is at most k-1. Exactly the same argument gives the blue cap by (13).
Thus the result is a (k,k)-avoider on n-h+sum_i W(x_i,y_i) vertices.
Maximum order proves (14). No independent-edge assumption is used.
The cap constraints suffice even if the actual H_i do not attain their
caps. They are also necessary for this particular construction if all
caps are attained: take an old clique of size a_c(J) and maximum
color-c cliques independently in the occupied blocks.

This is a packing bound, not merely a lower bound on a clique census.
It is exact as an optimization over arbitrary templates and patterns:
the original deleted vertices, each with caps (1,1), and template C[E]
satisfy the constraints and attain h. Every permitted cap choice can
be tested by finite common-neighbor clique computations. In particular
a template of h+1 singleton blocks is not the only possible route
to an order contradiction. No new rows need be sampled independently.

## 2. Explicit two-pattern inequalities

For feasible P,Q set u=u(P), v=v(P), z=u(Q), w=v(Q), and define
    delta_R = a_R(P)-a_R({P,Q}),
    delta_B = a_B(P)-a_B({P,Q}).
These are nonnegative by containment. Let B=W(u,v), the largest
order obtainable from one constant-pattern block P, and d=h-B>=0
by (14) with a singleton template.

Keep P at its full caps u,v. Join the two blocks entirely red.
The second block can have red cap min(z,delta_R) and blue cap w:
indeed the shared-old-red-clique cap is a_R(P)-delta_R, so the
total red cap for both blocks is
a_R(P)-delta_R+u+min(z,delta_R)<=k-1.
Individual red and blue constraints hold by the residual cap
definitions, and there is no blue clique meeting both blocks.
If the minimum is zero omit the second block. Consequently

    W(min(z,delta_R),w) <= d.                            (15)

For an entirely blue join, symmetrically,

    W(z,min(w,delta_B)) <= d.                            (16)

In the single-pattern saturated case B=h, (15),(16) force
delta_R=delta_B=0: whenever both capacities are positive,
W>=1. Thus every other feasible Q shares with P a maximum red
clique in P and a maximum blue clique in P's blue-neighbor set.
This recovers the deleted-one-vertex two-pattern obstruction but
applies even at a large residual Ramsey scale.

A sharper scale-dependent rigidity: suppose 1<=r<=z, 1<=s<=w,
and W(r,s)>d. Then (15) and monotonicity of W force delta_R<r,
and (16) forces delta_B<s. Explicitly,

    a_R({P,Q}) >= a_R(P)-r+1,
    a_B({P,Q}) >= a_B(P)-s+1.                            (17)

In particular if d<R(m,m)-1 and both Q residual caps are at
least m-1, then the two common clique caps fall short of the
corresponding P caps by at most m-2. This is an unconditional
cross-scale inequality for any retained induced graph of an actual
maximum-order C, not an assumption on random deleted patterns.
When d=0 and r=s=1, it gives the exact equalities above.

One may optimize by lowering the first block's red cap x in
1..u and taking the second red cap min(z,k-1-a_R({P,Q})-x).
For positive second cap, (14) bounds
    W(x,v)+W(min(z,k-1-a_R({P,Q})-x),w) <= h.
Use the color-swapped counterpart too. This is the two-block
optimization implemented in the accompanying finite test.
The unused slack in (15) cannot be treated as free capacity
without checking these common-neighborhood constraints.

## 3. Strict finite example and near-critical check

Take k=4 and G the 5-cycle. It is a red/blue triangle avoider
and every pattern is individually feasible. No partition of the
5 vertices into a red-independent and a blue-independent part
exists: both independence numbers are 2. Thus at least one
of the individual residual caps is 1, and the other is at most 3.
Since R(2,b)=b, every single-pattern block has order at most 3,
and all-red/all-blue patterns attain 3.

Yet the two patterns P=empty and Q=V(G), with an entirely red
join, admit caps (2,1) and (1,3) respectively. The corresponding
blocks are a red edge and a blue triangle. Their joint old red
cap is zero, their combined red cap is 3, and no blue clique
meets both. This extends G by 5 vertices while preserving every
old edge. A putative remaining budget h=3 passes every one-block
test but fails the two-block test. The example is not claimed
to be a Ramsey record; it establishes strict strength of the
criterion as a finite extension test.

The accompanying exhaustive bitmask test also examines induced
subgraphs of the actual Paley17 critical graph (k=4), deleting
vertices 17-h,...,16 for h=1,...,8. For each retained graph it
computes all feasible patterns, their exact clique caps, and the
maximum single/two-block packing using the known small Ramsey
table. At h=2, the single optimum is 1 and the two-block optimum
is 2, which saturates the true remaining budget. For h=3..8
the two-block optimum is 2, never above h; neither test closes
the gap. This is finite computational evidence only.

## 4. Exact remaining scale gap

(17) constrains all high-capacity Q once a near-budget-filling P
exists. The hard gap is to guarantee such a P or collection of
patterns at separated diagonal scales, and to show the relevant
red/blue intersection losses are simultaneously large enough to
contradict (14). Taking h=R(m)-1 and looking for u=v=m-1
requires a partition of the retained graph with both monochromatic
caps at most k-m. The earlier vertex-pattern replacement theorem
shows a transversal lower bound h, but supplies no upper bound
attaining it. Arbitrarily choosing a deletion E does not solve
this: the Paley17 calculation even has individual capacities
persistently equal to 1. Nor does (14) imply a multiplicative
or additive relation in diagonal k. The next useful test is
whether an extremal choice of E minimizing the two-color
partition transversal produces several near-budget patterns
whose common-clique losses are controllable; use (15),(16)
as exact gates, not as assumed conclusions. If no such pattern
exists, quantify the deficit through a deterministic packing
of more than two template types, checking all clique constraints
(12),(13).

## Verification scope

Input: 59994dffe24a3da8c31b0aeb27fc4442518c669c. Both complete recursive trees (input and immutable
42953bd31a6594aa198a65f5035f7feef97fd6f1 inventory base) were
read without truncation; all 28 source/receipt blob IDs for the
14 verified helpers matched. The exact receipts were fetched and
their source hashes checked against the inventory. The key reused
facts are exact Ramsey attainment, the old-edge-preserving
single extension characterization, and monotonicity under
induced restriction. No use of an unproved asymptotic inequality.
The new draft formalizes the two-block clique decomposition and
cap theorem, complement identity, Ramsey order consequence,
and numeric slack transfer. It does NOT yet formalize all
multi-template constraints or the selection of near-budget
patterns. No Lean compiler, lake, elan, or original workspace
is available locally; direct git access failed DNS resolution.
Independent subagents were not available. No verified helper
designation, official checker verdict, parent proof, or upstream
submission is claimed.
