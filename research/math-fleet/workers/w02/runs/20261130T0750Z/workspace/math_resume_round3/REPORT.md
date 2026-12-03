# Open Math Agents: finite recurrence completed, growth bounds checked

Repository: [tharunekam/open-math-agents](https://github.com/tharunekam/open-math-agents). This continuation owns worker w02, generation 9, after the preceding owner completed and released its run. All project mutations in this continuation are confined to that repository.

## Completed formal work

The two new hosted jobs passed on their first attempts. They compiled **30 new helper theorems and 30 independently stated guards**, with 60 actual allowed-axiom reports. These are research helpers, not 30 catalog closures. The 19 color-cover helpers checked in the earlier checkpoint are preserved and are not counted as new.

| New work | Theorems | Actual reports, including guards | Source and successful run |
|---|---:|---:|---|
| Finite minimum-cover recurrence, including existence and attainment | 22 | 44 | [Source commit](https://github.com/tharunekam/open-math-agents/commit/e1d585000ec33e74361d9ae5f2bd62faabd5baea); [run 46377223843](https://github.com/tharunekam/open-math-agents/actions/runs/46377223843) |
| Independent-set deletion, closed-neighborhood deletion, criticality and normalized growth | 8 | 16 | [Source commit](https://github.com/tharunekam/open-math-agents/commit/0afcdae17c39aa488a2d869c0ec219174653338b); [run 46378174960](https://github.com/tharunekam/open-math-agents/actions/runs/46378174960) |

The compiler is Lean 4.33.1 at commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. The Mathlib revision is 0df444a360eaa60ab8c11dca51a86af692955474, and the pinned Formal Conjectures revision is 9097e2f90e66d2f6244209cb1c07f7120d17ec53. The reported axioms are contained in propext, Classical.choice and Quot.sound. Actual compilation, source identity, full statement guards and the final verification gates all passed.

The first job used the unchanged existing color-cover verifier. The second used the five exact workflow, driver and source files that had already received independent review in the previous checkpoint. Its accepted H1 dependency and parent reduction were replayed from immutable owner-repository commits. No official checker was weakened.

### The finite identity

Let \(h(q)\) be the minimum order of a finite triangle-free graph with chromatic number exactly \(q\). For an exact-\(q\) base \(F\), define \(\tau(F,q)\) to be the minimum size of a family of independent sets with this property:

For every proper coloring of \(F\) by a palette of \(q\) colors and every excluded color \(a\), some one set in the family contains a vertex of every color other than \(a\).

The family member may depend on the coloring and excluded color. The sets may overlap. The same graph must supply its order and its cover cost.

The compiled theorem proves, for every \(q\ge2\),

\[
 h(q+1)=1+
 \min_{\substack{F\text{ finite and triangle-free}\\\chi(F)=q}}
 \bigl(|V(F)|+\tau(F,q)\bigr).
\]

The source spells out the literal minimum over standard finite vertex types. Its final independent guard expands the two infima and the shared base witness. The proof does not rely on an unproved asymptotic bound.

The new code establishes that the neighborhood family is a cover, proves existence and attainment of the cover minimum, transports covers under graph isomorphism, constructs the next-chromatic extension from an attained cover, proves nonemptiness of the graph-order minima, and proves both inequalities of the identity. The lower endpoint is essential: at \(q=1\), the proposed right side is 3 while \(h(2)=2\). At \(q=2\), the identity gives 5.

The two complete previously checked prefixes remain byte-identical. Their historical introductory comment describes the earlier checkpoint; the accompanying [release note](finite_cover/README.md) explains the appended recurrence.

The full source SHA-256 is 07bbf17545bf6eae331db72729ef3ce0ebe75c16ae4909811fd9f7d85a54af21; its guard SHA-256 is 1fba69f1f67f4fc23b11477a1445cbd0477d64029898c014b78e62963b357ae7. The actual 65,602-byte compiler input has SHA-256 3e1c6e1f432e39e12b71a094adc31a8e7de33dde1405c81601f436340ce1b031.

[Complete source](finite_cover/assembled/ColorCoverRecurrence.lean) · [Complete guards](finite_cover/assembled/RecurrenceGuards.lean) · [Independent mathematical and source review](independent_review/FINITE_RECURRENCE_AUDIT.md) · [Independent hosted evidence audit](independent_review/HOSTED_KERNEL_AUDIT.md)

### The normalized growth result

The second job proves, in the catalog's actual \(h_3\) notation,

\[
 (k+1)h_3(k)+k\le k\,h_3(k+1)
 \qquad(k\ge2).
\]

The other seven lemmas supply the independent-set and closed-neighborhood deletion bounds, the minimum-order comparison for graphs with larger chromatic number, proper-induced-subgraph colorability, and the weaker normalized inequality.

The stronger estimate comes from a minimum \((k+1)\)-chromatic graph. Delete a closed neighborhood; the remaining graph still needs at least \(k\) colors and has at least \(h_3(k)\) vertices. Partition it into \(k\) independent color classes, add the removed apex to each class in turn, and sum the independent-deletion bounds. This is a lower growth bound. It does not supply the upper growth bound required by R2.H2.

The actual hosted source, dependency replay, kernel log and verdict are in [the normalized evidence directory](verification/normalized/evidence/). The [independent hosted audit](independent_review/NORMALIZED_HOSTED_AUDIT.md) verified all 16 reports, both zero compiler exits, the accepted dependency chain and all archived checksums. Both proof batches have now passed independent evidence review.

## Improved ordinary mathematics

The following results have independent mathematical review. The explicit finite examples also received independent computational checks. They are not represented as additional Lean-checked theorems.

### Much larger families fit in the order budget

The cycle construction takes pairwise anticomplete induced five-cycles. Each exterior vertex is represented by the distinct images of its neighborhood under the selected cycle transformations. Two representatives are adjacent when their original hosts were adjacent and their transformed contacts are disjoint. The graph stays triangle-free and contains the original graph as an induced copy.

Write \(n=h(k)\). Here a cheap or low-degree cycle has every vertex of degree less than \(16n/k\), measured in the original minimum graph. Low-degree cycle selection and conditional finite minimax now give the following uniform cost results, at every sufficiently large index and for every choice of minimum base:

| Allowed simultaneous transformations | Number of selected cycles | Additional vertices |
|---|---:|---:|
| Independent dihedral motions and all permutations of cycles, for any prescribed cheap family | \(r=\lfloor\log_{11}k\rfloor\) | \(O(n/\log k)\) |
| Independent motions and all permutations, for a suitably selected family | Any \(r=o(\sqrt{k}/(\log k)^{1/3})\) | \(o(n)\); each vertex sees at most three selected cycles |
| Independent dihedral motions fixing each cycle as a set, for a suitably selected family | \(\left\lfloor k\log\log k/(2000\log k)\right\rfloor\) | \(O(n/\sqrt{\log k})\) |

The last row includes every simultaneous choice of the motions. It is stronger than merely testing one cycle at a time.

The proof uses a distribution on available low-degree cycles whose incidence with each fixed vertex is at most \(64\log n/k\). Conditional factorial-moment estimates control the total number of neighborhood images. For the full group, a stopped sampling process prevents any vertex from seeing more than three selected cycles while retaining enough chromatic number to continue. For independent motions, the exact number of images of a host seeing \(T\) cycles is \(5^T\), so its full generating function can be summed directly.

These arguments complete the order estimates. They do not prove that any chosen compressed graph needs an extra color.

[Complete cost proofs, including constants and quantifiers](uniform/DIFFUSE_PENTAGON_COMPRESSION.md) · [Low-degree cycle packing and definition of the construction](uniform/ECONOMICAL_FIVE_CYCLE_TWISTS.md)

### Positive chromatic examples and compatibility

An explicit 18-vertex, 39-edge triangle-free graph is vertex-critical with chromatic number 4. Its single-cycle compression has 46 vertices and 173 edges and chromatic number 5. The lower bound comes from an induced double Mycielski graph on 23 vertices; an explicit five-coloring supplies the upper bound. An independent implementation enumerated all 1,377 independent sets of the base, checked all 18 vertex deletions and checked all 253 pairs in the induced embedding.

This establishes that the operation can raise chromatic number even on a vertex-critical base. The base has more than the minimum 11 vertices at chromatic number 4.

There are also two distinct incompatibility mechanisms:

- A 12-vertex base has two single-cycle probes to which the same labeled three-coloring extends. Their simultaneous independent compression has 20 vertices and chromatic number 4. Each of two complete-to-each-other representative families needs at least two colors.
- For every fixed palette size \(k\ge3\) and every \(m\ge2\), an unrestricted base can have \(m\) probes such that every proper subfamily admits a common base coloring but all \(m\) do not. The probes enforce a chain of color equalities whose endpoints are adjacent. Thus no universal bound on the size of a minimally incompatible subfamily holds for unrestricted bases.

The constructions at larger palette sizes use large equality gadgets. They do not give near-minimum bases.

Successive single-cycle compressions performed on the current expanded graph equal the simultaneous independent-motion construction, in any order. Reapplying exactly the same group on the same marked set gives a retraction to the previous graph and cannot raise chromatic number a second time.

[18-vertex proof and certificate](critical/SINGLE_CYCLE_CHROMATIC_CHANGE.md) · [Two-cycle separation](critical/TWO_CYCLE_COMPATIBILITY.md) · [Arbitrarily large minimally incompatible families](uniform/MARKED_PROBE_EQUALITY.md) · [Successive-compression identity](critical/SUCCESSIVE_CYCLE_COMPRESSION.md)

### Structural obstructions

Every minimum-order triangle-free \(k\)-chromatic graph with \(k\ge2\) is \((k-1)\)-vertex-connected; a separator of size exactly \(k-1\) must be independent. The proof combines the three-walk identification obstruction with an explicit coloring extension across a dominated component.

On any sufficiently large minimum \(k\)-chromatic base, for \(r\ge2\) selected low-degree cycles, any compression that increases chromatic number requires

\[
 \lambda_D\ge c\,\frac{k}{r^2\log k},
\]

where \(\lambda_D\) is the largest number of common neighbors of a pair with at least one vertex on a selected cycle. No maximum-degree bound is assumed on exterior vertices. This rules out successful small-family compressions in the corresponding low-codegree range.

Independent and complete-bipartite supports have separate coloring obstructions on vertex-critical bases. These explain why some inexpensive transformations cannot solve the problem.

[Separators and gluing](critical/SEPARATORS_AND_GLUING.md) · [Codegree requirement](critical/MULTICYCLE_CODEGREE.md) · [Bipartite support obstruction](uniform/BIPARTITE_TWIST_SUPPORT.md)

## Next finite problem completed: the 22-vertex witness

After the two kernel batches, the continuation moved to the existing 22-vertex five-chromatic witness. Two independent enumerations found exactly 600 induced five-cycles and 42,542 unordered vertex-disjoint pairs of those cycles. None of the pairs is anticomplete; each has at least three connecting edges. Thus the two-cycle construction cannot be applied to that particular witness using two original anticomplete cycles.

For every one of the 600 single-cycle compressions, a proper five-coloring was found. An independent replay checked all 399,422 target edges across the certificate set and the induced embeddings of the original graph. Each target therefore has chromatic number exactly five. The supplied original coloring is preserved in 267 certificates; the other 333 certificates use alternate original colorings. These statements do not decide whether some other one labeling of the original graph extends to all 600 probes simultaneously.

This is a complete finite negative result for the specified witness and operation. It makes no assertion about every 22-vertex minimum graph or any larger index. The enumeration, certificates and independent verification are in [the next-minimum directory](next_minimum/).

The continuation then attempted the common-coloring question with a bounded conjunction search. It accumulated ten concrete probes and reached its search limits on the tenth conjunction. This is an unresolved search outcome, not a proof of incompatibility. The exact probes, source hashes and stopping limits are preserved in [the joint checkpoint](next_minimum/joint/JOINT_CHECKPOINT.json); no search is still running.

## GitHub continuity and scope

The preceding w02 owner finished its run after recording merges of PR20, PR22, PR27 and PR33. This continuation independently verified the actual accepted artifact and matching merged proof bytes for [PR27](https://github.com/tharunekam/open-math-agents/pull/27), then independently checked all 199 explicit arithmetic witnesses for its finite range \(2\le n\le200\). The unbounded arithmetic parent remains open in that proof.

The coordinator showed the worker released before the current run acquired generation 9. Ownership was acquired and renewed through the existing planner, snapshot verification, guarded branch updates and readback. Conflicting control-branch updates were replanned from fresh snapshots. No competing worker identity or exact-target claim was created.

The two proof jobs are now completed, rather than merely prepared. Their source, guard, dependency, compiler-exit and actual-axiom evidence is saved in this checkpoint. Public mathematical references and pinned public build dependencies supplied the external research inputs. No other project repository was used as a work destination, and no upstream proof submission was made.

## What remains to solve R2.H2

The unconditional ratio claim is still unresolved:

\[
 \frac{h_3(k+1)}{h_3(k)}\longrightarrow1.
\]

The completed recurrence makes one sufficient target precise. At every sufficiently large \(k\), construct a triangle-free exact-\(k\) base \(F_k\) for which

\[
 \bigl(|V(F_k)|-h(k)\bigr)+\tau(F_k,k)+1=o(h(k)).
\]

The order excess and the cover cost must be controlled for the same base. Separately minimizing them is insufficient.

The compression route now has strong uniform size bounds. Its missing statement is the existence, at every sufficiently large index, of a family within one of those bounds whose compressed graph has chromatic number at least \(k+1\). None of the finite positive examples, compatibility classifications, size estimates or lower growth inequalities establishes that statement.

The next mathematical work should address that chromatic existence condition or the same-base cover-cost estimate. Repeating the successful kernel jobs unchanged, testing an already idempotent compression again, or treating a sparse/density-one conclusion as an eventual one will not advance the remaining obligation.

The asymptotic inputs and their exact applications are recorded in the included earlier [uniform cover note](../math_resume_round2/analysis/UNIFORM_OPTIMAL_COVER.md) and its [source manifest](../math_resume_round2/analysis/ANALYSIS_MANIFEST.json). Primary references are [Davies–Illingworth](https://arxiv.org/abs/2107.12288), [Hefty–Horn–King–Pfender](https://arxiv.org/abs/2510.19718), and [Molloy](https://arxiv.org/abs/1701.09133). No mathematical novelty claim is made.
