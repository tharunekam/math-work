# Independent ordinary mathematical review of the exact Erdős 743 H2 bridge

Reviewer: `/root/fleet_control`, separate from the author `/root/fleet_w01_w05`.

**Verdict: pass for the frozen ordinary proof.** No substantive mathematical flaw or missing target hypothesis was found after adversarial review. This verdict is not a Lean check, official target closure, novelty assessment, or permission to submit an occupied target.

## Exact bytes and source

- Reviewed artifact: `H2_MATH_PROOF_AUDIT.md`.
- SHA256: `49d3edfeadbe28f804ccd61bafd694c6335ed9d816bfc56ebdf0c5ad73c13a17`.
- Exact target: `Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.H2`.
- Declaration: `OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1.H2`.
- Target repository: `tharunekam/open-math-agents`.
- Target source commit: `528f38f78a24a16b211dc1bb4b27fe3e1b376221`.
- Target path: `reductions/Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.lean`.
- Exact target source blob read: `66668b714da69477fcc672afcba8906d04f32be6`.
- Target source SHA256: `c48dd0360c7c6aa379fc0ce1ba091437ce5b97e0afbf563721346a3229f00328`.
- Factor/pool source read at fork commit `5819fbacc7926a631dbf771c80e0a55a69333c45`: `research/math-fleet/workers/w02/runs/20261130T002805Z/verification/FactorRelationBridgeCheck.lean`.
- Factor/pool blob: `8e0bb295a8eaffa2b6330f5c8b555d0427422a0b`; SHA256 `f5a5241901ed106146ae4593b237428bb80ed0c15ea683effc9e7a0b4172b7bf`.

The reviewer read the exact H2 source, the full mathematical draft, and the actual factor/pool theorem statement and implementation. The previously committed independent compiler report for that helper was also read as historical evidence; it does not verify the new proof.

## 1. Quantifier fidelity and constants

The target requires: for each `0<mu<=1`, choose `q>0`; for every `0<p<q`, choose `d>0`; then all sufficiently large `n` must work uniformly for every allowed `C`, `host`, `D`, and `A`. The proposed `q=mu^4/65536`, `d=mu^2*p/4096`, and eventual conditions `n>=2`, `mu*p*n/2>=16`, `log n>=8/mu` have exactly that dependency order. The threshold is independent of graph data. The endpoint `mu=1` is retained.

With `m=p*n/2`, `W=d*n/log n`, `h=mu*m/8`, `B=mu^2*m/128`, and `K=ceil(mu*m/2)`, all denominators are positive. The checked inequalities are

`W/m <= mu^3/16384`, `K<=9*mu*m/16`, `K+h<=11*mu*m/16`,

and `M>=7*m/8>0`. Thus `K>0` and the left token type is nonempty. No integrality is assumed for the real cutoffs or deletion budget.

## 2. Complete source-hypothesis map

The nine rows below refer to the nine conjuncts inside the source's definition of H2, not to the separate top-level propositions H1 and H3.

| Source conjunct | Legitimate use in the argument |
| --- | --- |
| Sum of `w(u,k)` equals `|D_u|` | Balance of the actual leaf-token sigma type and destination subtype. |
| Near equality `|D_u|` to `m` | Bounds on common side size `M`, positivity, and factor-degree comparison. |
| `w(u,k)<=W` | Same-label pair count and both one-round damage increment bounds. |
| Left degree estimate only when `w(u,k)>0` | Applied only to labels of actual tokens, which supply this strict positivity. |
| Right weighted-degree estimate only for `y in D_u` | Applied only to vertices in the right subtype and to active column tests. |
| Codegrees only for distinct active guest labels | Applied only to pairs of actual tokens with different labels; each label is active. |
| Distinct-host overlap bound | Applied only at stages `u<v`, never at `u=v`. |
| Total weight per guest | Sum of deterministic row credits. |
| Destination-weight sum with premise `y in A_k` | Applied only to those summands already restricted to `y in A_k`, before summing the initial right degree. |

No tree property, core freshness, host orientation, absence of loops, or preexisting parent embedding enters this proof of H2.

## 3. Same-label second moment and cut bound

For a token subset of size `s`, the number of ordered same-label pairs, including the diagonal, is `sum_k r_k^2<=W*s`, since every `r_k<=w(u,k)<=W`. Treating each of those pairs by the row-degree bound is legitimate; the codegree hypothesis is used only for distinct labels. Overcounting the same-label contribution gives the stated second moment.

Expanding around `mu*s` gives the variance upper bound

`4*p*mu^2*m*s^2 + (1+p)*mu*m*W*s`.

The coefficient `4p` is correct: `(1+p)-2(1-p)+(1+p)=4p`. Cauchy-Schwarz over any right subset of size `t` gives the asserted discrepancy bound. For `s,t>h`, the two error coefficients are at most `mu^2/256` and `mu^2/128`, whose sum is below `mu^2/64`. Thus the initial density `7*mu/8` is justified.

Deleting at most `B` neighbors per vertex removes at most `B*min(s,t)` edges from any cut. Since both sides exceed `h`, the residual density is at least `(7/8-1/16)*mu=13*mu/16`. No independence or random-graph assumption is used.

## 4. All cuts and the exact matching-pool interface

The residual minimum degree is at least `(1-p)*mu*m-B>=111*mu*m/128`, exceeding `K+h<=88*mu*m/128`. Also `(13/16)*mu*M>=91*mu*m/128`, exceeding `K<=72*mu*m/128`.

If `s+t<=M`, the real cut inequality is trivial. Otherwise a side of size at most `h` gives the cut through its minimum degree; if both sides exceed `h`, use `st>=M*(s+t-M)`. This proves every required cut, including empty and full subsets.

The actual declaration `FleetFactorBridge.exists_matching_pool_of_cut` requires finite left/right/edge types, nonempty left side, injective paired endpoints, positive integer `K`, equal side cardinalities, and all natural-number cuts `K|S|<=K|V|+|E(S,R\V)|`. Taking the edge type to be the subtype of legal token/destination pairs gives genuine endpoint injectivity and excludes parallel-edge collapse. The complement identity `|R\V|+|V|=M` translates the real cut result to the exact natural inequality without unjustified truncated subtraction.

The helper returns a finite set of exactly `K` legal equivalences with at most one member using a given token/destination pair. Uniform choice therefore has marginal at most `1/K<=4/(mu*p*n)`. The draft does not confuse the alternative matchings with simultaneously selected assignments or claim uniformity over all perfect matchings.

## 5. Frozen tests and deterministic credits

At stage `u`, each future row test counts newly used destinations of its guest in the prescribed future neighborhood. Within the selected matching those destinations are distinct, and residual legality makes them new for that guest. The increment is at most `w(u,k)<=W`, and its expectation is bounded by the stated edge-marginal union bound.

A column test changes through at most one token, because a matching uses a destination at most once. Residual legality prevents that guest's indicator from already being one. The increment is therefore at most `w(v,k)<=W`, with exactly the weighted first-moment bound in the draft. The source's final premise `y in A_k` is preserved when summing credits. Row total credit is at most `8*p^2*n/mu^2`; column total is at most `25*p^2*n/mu^2`.

Freezing tests for host `v` at stages `u>=v` is essential and correctly implemented in the argument. A frozen test no longer purports to equal the unrestricted final used-set count. Immediately before processing `v`, its tracked load is exactly the relevant graph damage. No distinct-host overlap bound is applied to equal hosts.

## 6. Noncircular exponential-potential induction

Initially the potential is the positive test count `N<=2*n^2`. If it remains at most `N`, each test load is bounded by `2*A+W*log(2*n^2)`. The numerical calculation gives a strict upper bound `(49/128)*B<B`. Thus a valid local pool exists at the current host before any option is selected: the argument does not assume a successful full schedule to construct one.

For every test the increment `c` lies in `[0,W]`, the deterministic credit `a` is nonnegative, and `E[c]<=a`. The chord bound `exp(c/W)<=1+2*c/W` and `1+x<=exp(x)` imply

`E[exp((c-2a)/W)]<=1`.

Multiplying by current test weights and summing uses only linearity of finite averaging. It does not assume independence among matching edges, among tests, or across rounds. At least one member of the nonempty finite pool does not increase the potential. Frozen tests have both increment and credit zero. This closes a genuine finite induction through all hosts.

## 7. Reconstruction and conclusion

Each actual omitted token belongs to exactly one local graph, so the schedule defines its destination. Local legality gives membership in `D(host(k,x))` and `A_k`. Equal destinations for two leaves of one guest imply equal tokens if their hosts agree; if the hosts differ, the later assignment violates freshness. Hence each guest map is the exact required embedding. Equal hosts and equal destinations for any two guest tokens imply equality of the tokens by one local matching, and therefore equality of guest labels, as required by H2.

The proof supplies a complete ordinary mathematical route for this exact intermediate H2 statement, using the already established finite factor/pool theorem. It is not a proof of the parent Erdős problem by itself. It has not been translated into a complete Lean proof or checked by the official target checker. Existing target occupancy, current eligibility, novelty, and acceptance were not assessed outside the authorized fork.

## Nonblocking editorial observation

The final appendix's phrases “H1 gives balance” and “H2 ... gives M>0” should be understood as source estimates (1) and (2), as explicitly mapped above. They do not invoke the distinct top-level proposition H1. This shorthand causes no mathematical gap; a future prose revision can make the labels explicit.

## Verification actually performed

The reviewer independently rederived the inequalities and all mathematical implications, read the exact source and helper code, and checked the frozen file hash. No new Lean process, official checker, numerical graph experiment, external submission, or repository write was performed by the reviewer. The author's diagnostic arithmetic checks were not substituted for this proof audit and were not rerun unchanged.
