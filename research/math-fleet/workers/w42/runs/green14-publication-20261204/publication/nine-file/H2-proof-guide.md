# The checked Green14 H2 endpoint argument

**Exact result.** Color the integers 0 through 216 red or blue. Assume that 74, 108 and 112 are red; that 83 and 109 through 111 are blue; that there is no red three-term arithmetic progression; and that there is no blue fifteen-term arithmetic progression. Then some integer $d$ with $1\le d\le108$ has both $217-2d$ and $217-d$ red.

This is the registered gap-112 H2 case under the existing Green14 reduction. It does not establish the full Green14 conjecture. The official Lean conclusion gives $d:\mathrm{Fin}\,109$ together with $0<d.\mathrm{val}$; the two values of $t:\mathrm{Fin}\,2$ select precisely the two displayed red positions.

## Why the four proofs suffice

The [checked reduction](https://github.com/tharunekam/open-math-agents/blob/ac86dce4f670f18b9f4a55f6dbfcc26faba89ad3/reductions/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.lean) considers the first red position among 85, 87 and 89, or the possibility that all three are blue. These four rows are disjoint and exhaustive:

| Case | Additional colors | Official leaf | Source |
|---|---|---:|---|
| H1 | 85 red | 11177 | [Lean](https://github.com/tharunekam/open-math-agents/blob/ac86dce4f670f18b9f4a55f6dbfcc26faba89ad3/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1.lean) |
| H2 | 85 blue, 87 red | 11178 | [Lean](https://github.com/tharunekam/open-math-agents/blob/ac86dce4f670f18b9f4a55f6dbfcc26faba89ad3/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.lean) |
| H3 | 85 and 87 blue, 89 red | 11179 | [Lean](https://github.com/tharunekam/open-math-agents/blob/ac86dce4f670f18b9f4a55f6dbfcc26faba89ad3/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H3.lean) |
| H4 | 85, 87 and 89 blue | 11180 | [Lean](https://github.com/tharunekam/open-math-agents/blob/ac86dce4f670f18b9f4a55f6dbfcc26faba89ad3/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H4.lean) |

The reduction's actual theorem consumes these four propositions and returns the registered parent case. No extra assumption about an unexamined color is required.

## Why an endpoint progression yields the required pair

In each leaf the proof extends the coloring by making the new endpoint 217 red. The finite obstruction certificate, together with its Lean soundness proof, forces either a monochromatic blue progression of length fifteen or a monochromatic red progression of length three on the extended interval. The certificate is the case-specific computational work; the endpoint argument alone does not prove that such a progression exists.

A blue progression cannot use the new endpoint because it is red. A blue progression entirely inside the old interval contradicts the hypothesis. A red triple entirely inside the old interval also contradicts the hypothesis. The remaining possibility is a red triple of positive step $d$ ending at 217. Write its first term as $a$. Then $a+2d=217$, so $1\le d\le108$ and its first two terms are exactly $217-2d$ and $217-d$. Both lie in the original interval and retain their red color. This proves the desired pair.

The four independent leaf files expose their exact registered targets as `OMA.solution`. Their finite computations are checked inside the Lean proof. All four passed the unchanged official checker with zero exit status and the permitted axioms `propext`, `Classical.choice`, and `Quot.sound`. The reduction passed with only `propext`. [Leaf run](https://github.com/tharunekam/math-work/actions/runs/47422259524) · [Reduction run](https://github.com/tharunekam/math-work/actions/runs/47424781624) · [Exact-source submission](https://github.com/lefttosolve2/open-math-agents/pull/193849).

The larger combined H2 candidate timed out. It is a separate file and is not used in these four accepted leaves or their accepted reduction. Upstream publication and ledger credit are tracked separately from the checker verdicts.
