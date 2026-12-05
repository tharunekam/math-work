# Near-maximum exchange components in deletion-critical graphs

This is an auxiliary deterministic structural restriction, not an asymptotic formula or prize solution. It extends the previously checked MaxExchange.lean support inequality to near-maximum matchings and component packing. No priority claim is made for the general matching facts.

Let H be a finite simple graph, S a maximum independent set, a=|S|, and 0≤r<a. For every independent I with |I|≥a−r, let X=I∖S and Y=S∖I. The bipartite graph of H-edges from X to Y admits an injection matching all X into Y. Every Z⊆X is independent and its support N(Z)∩S is contained in Y. If that support has fewer than |Z| vertices, replacing it in S by Z contradicts maximal cardinality. Hall's theorem applies. Every matching covering X leaves exactly a−|I|≤r vertices of Y unmatched.

Define E_{S,r} to be the spanning graph on V(H) containing an edge ux, u∈S and x∉S, exactly when it occurs in a matching covering X for some independent I with |I|≥a−r. Include isolated vertices. E_{S,r} increases with r. Include all possible matching edges, not just an arbitrary chosen matching or every edge from X to Y.

For every component C of E_{S,r} and every such I, a Hall matching for I restricts to a matching of (I∩C)∖S into (S∩C)∖I. Hence

    d_C(I) := |S∩C|−|I∩C| ≥ 0,
    Σ_C d_C(I) = a−|I| ≤ r.

At r=0 every maximum independent set has exactly the same number of vertices in each component. For general r the total component capacity loss is at most r. In particular any union W of components with |W∩S|≥r+1 has α(H−W)≤a−r−1. These facts hold without triangle-freeness.

## Robust active-neighbour bound

Let δ_r be the minimum order of a vertex deletion W with α(H−W)≤a−r−1. For T⊆S, t=|T|>r, set B=N_{E_{S,r}}(T). An independent I of size ≥a−r avoiding T and some outside set Y must match at least t−r distinct members of T to distinct members of B∖Y. If |B|≥t−r−1, delete T and all but t−r−1 members of B. Otherwise delete T alone. Therefore

    δ_r ≤ max(t, |B|+r+1).

For t<δ_r this gives |B|≥δ_r−r−1. A deletion-critical graph as in CriticalSubgraph.md satisfies δ_r≥ceil(f(a)−f(a−r−1)). With r=0 and t=1, every member of every maximum S has at least δ_0−1 potential matched partners in maximum independent-set exchanges. With r=t−1, the stronger active-neighbourhood form of the closed-neighbourhood estimate is

    |N_{E_{S,t−1}}(T)| ≥ ceil(f(a)−f(a−t))−t,

whenever t<ceil(f(a)−f(a−t)). This restricts partners in actual near-optimal exchanges, not arbitrary edges of H.

## Component packing and necessary macroscopic exchanges

Fix 1≤t≤a, r=t−1, and integer s≥1. Give each E_{S,r} component weight |C∩S|. Let A_s be the total weight of all positive-weight components of weight at most s. Greedily accumulate those components into disjoint groups until each group reaches weight t. Each completed group has weight between t and t+s−1; the leftover has weight at most t−1. The vertex union of every completed group has order at least δ_{t−1}, by the component capacity property. The completed unions are disjoint, so their number is at most floor(n/δ_{t−1}). Hence

    A_s ≤ floor(n/δ_{t−1})(t+s−1) + t−1.                 (1)

For deletion-critical graphs with f(j)=c j²/log j for j≥3, δ_{t−1}≥D=f(a)−f(a−t). Shearer's established upper bound gives n≤(1+o(1))a²/log a for triangle-free graphs as a→∞ (see the W121 pinned bounds).

If t→∞, t=o(a), and s/t→ε≥0, differentiating f gives D=(2c+o(1))at/log a. Divide (1) by a:

    limsup A_s/a ≤ (1+ε)/(2c).                          (2)

For c>1/2 and any fixed ε<2c−1, a positive fraction of every maximum S of a hypothetical deletion-critical counterexample must lie in components whose S-weight exceeds εt. If all components have S-weight o(t), (1) implies n≥(2c−o(1))a²/log a, contradicting the known upper coefficient 1.

If instead t=floor(θa) and s=floor(εt) for fixed 0<θ<1 and ε>0, then D=(c(2θ−θ²)+o(1))a²/log a. Equation (1) yields

    limsup A_s/a ≤ θ+(1+ε)/(c(2−θ)).                    (3)

For each c>1/2 choose sufficiently small positive θ and ε to make this right side <1, by continuity at θ=ε=0. A positive fraction of every maximum S is in components each containing at least (εθ+o(1))a members of S, so at least one macroscopic active exchange component is necessary at this linear near-optimality scale. If the available upper coefficient were L rather than 1, replace 1 in the numerators of (2) and (3) by L.

The conclusion is a necessary condition, not a contradiction in general. The unresolved task is to control large active components or find another genuine sharp upper-bound proof. This excludes a strategy treating all near-optimal exchanges as independent bounded-size local choices without first proving an appropriate small-component theorem.

## Evidence

NearExchange.lean is a research module candidate for the maximum-set Hall injection, unmatched-cardinality deficit bound and closed-set hitting implication. It is not OMA.solution. The pinned compiler result must be read before treating it as Lean-checked. A finite audit enumerating 6,228 triangle-free graphs through order 6, all 15,225 maximum sets, and 320,664 independent-set matching comparisons has passed locally; its source and result are to be committed separately. The audit compares all completed injections with fixed-edge augmenting-path tests, and calculates deletion independence numbers independently. It is not an official checker or evidence of a full asymptotic theorem. The cash-prize root remains open.
