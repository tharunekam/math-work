# Erdős 827 — four-face collision budget
2026-11-29 UTC. Complementary research only; no exact-target lease or external claim.

## Scope and prior work
Seed: Erdos827.erdos_827.variants.n_five_le. The target is universal: every 37-point set in general position has five points whose ten triangle circumradii are distinct. The paper https://arxiv.org/abs/1402.6276 states the 37 bound, but its counting argument does not by itself settle the overlap case where two equal-radius triples share an edge. This gap is already known in the upstream reductions. No counterexample to the universal statement is claimed.

Reviewed upstream main:
- reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.lean (blob c4bc6066d8748f3c38ba0e280c4bd90fac92d7f3): shadow_budget, tri_bound, ordered pair and vertex budget; credits retained to @ivillar, @Genbox, Marcus Buffett, @lettucrisp and the reduction authors.
- reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.lean (blob e23a6b8d42c153db20905ce35cf8bcd7a39c7c1f): Erdos827Fan.complete_block, chord_sum.
- proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H1.lean (blob 539af7db7a44feb966eea5d1717522efa1acd6d1): @bnb9001's adj_lower4 and four-cycle vertex count; its generic count permits three equal faces without requiring all four equal.
- reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.lean (blob c3e56cbd1c987fcf7e94daddea78eb94ae4afa1e): existing one-dense-radius route through fan cycles and hyperbola incidences. Do not restart that proof.

## Exact multiplicity identity (mathematical derivation)
Let d be the number of bad four-sets (some equal-radius faces), d22 the number with radius multiplicities (2,2), and d4 the number with all four faces equal. Let A count ordered distinct equal-radius triples sharing two vertices. Every such ordered pair belongs to exactly one four-set, its union. Three equal-radius faces force the fourth to share that radius by the already merged complete_block theorem: the three faces share a common vertex; no four concyclic ensures distinct centers. Hence (3,1) cannot occur in general position. The possibilities (1,1,1,1), (2,1,1), (2,2), (4) contribute 0,2,4,12 ordered pairs respectively. Therefore A = 2d + 2d22 + 10d4. The old d3 (at least 6 ordered pairs over the four-set) equals d4. This is stronger than the generic adj_lower4 inequality; the geometric closure is essential.

Define deficit = sum over 666 chords of (34 minus the number of ordered equal-radius completion pairs). Each chord has 35 completions and each radius occurs at most twice, giving A+deficit=22644 (the existing weaker <= version suffices below), and deficit even. Define EX as the sum over apex and radius of e*max(e-12,0), where e counts link edges. Define E as the number of five-sets containing no bad four-set. If no rainbow five-set exists, every E set has a collision of two triangles meeting only at its apex.

## Sharpened inequality
The existing shadow count gives E+25d >= 389277 (= C(37,5)-46620). Existing vertex count gives 2E+4A <= 279720+EX+16d3. Combine with the exact multiplicity identity:
  EX >= 498834-21A+50d22+234d4
     >= 23310+21*deficit+50d22+234d4.
These are ordinary integer linear combinations, not a claim that the full geometry theorem is formally proved.

The factor 16 in tri_bound can be improved to 12. Its proof embeds each qualifying (a,T) flag in the union over four-sets Q with at least six ordered equal-face pairs of Q x Q.powersetCard 3. But the original flag predicate includes a in T, so restrict each product to the incidence filter. Each Q has four triples, each incident to exactly three vertices, so its filtered product has 12 elements. All the original witnesses still land in the restricted union. Thus the same vertex counting proof with the tighter bound gives 2E+4A <=279720+EX+12d4 and
  EX >= 23310+21*deficit+50d22+238d4.
In particular, at most 26 dense (apex,radius) pairs remain impossible since e<=36 gives EX<=26*864. With at most one dense radius per apex, EX<=31968, giving 21*deficit+50d22+238d4<=8658, hence d4<=36, d22<=173, deficit<=412 (evenness). The one-dense branch already has a separate upstream solution route; this is a cross-check, not a new claim on it.

## Rich-radius route
Using @bnb9001's existing vertex_bound4 (2E_a+3A_a<=S_a+1260+2tri_a+4I_a), sum over a; each ordered shared-edge pair contributes twice to A_a, S total <=256410+EX, and sum tri_a<=12d4 by the incidence argument above. Let I be the apex/fan-four-cycle incidence count. This gives 2E+6A<=303030+EX+24d4+4I, so
  EX+4I >= 45288+19*deficit+50d22+226d4.
Under the one-dense assumption this yields 4I>=13320+19*deficit+50d22+226d4 (stronger than the existing coarser numerical lower bound). Keep the general EX version for the multiple-dense residual.

Separately, pending #91854 proposes 778554<=46d+E1 and E1+18*deficit<=803862; #96127 and #96137 are corresponding pending children. If both proposed inequalities hold, substitution gives
  41*deficit+46*d22+230*d4<=546120.
This is conditional on those pending statements, not a merged result. No proof is submitted against them.

## Verification and handoff
A companion standalone Lean arithmetic draft packages these linear implications; Lean is absent in the local environment and the file has NOT been compiled, axiom-audited, independently reviewed or official-checker tested. No theorem/acceptance credit. Python exhaustive enumeration of 4^4 labelled four-face color patterns verified the multiplicity table conditional on excluding (3,1); this is only a finite arithmetic sanity check, not geometric verification. All constants checked by Python integer arithmetic.
Next: verify incident flag count in Lean (reuse card_filter_prod and exchange), instantiate the geometry-specific identity via complete_block and the existing chord fiber count, and check the rich-radius branch prerequisites/availability. Then seek independent review and run the official checker for any legitimately free exact obligation. Do not claim a pending root or its child proof. Novelty against unmerged work is unverified.
