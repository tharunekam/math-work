# Construction reductions for the Q7 physical cap

These reductions use the fixed four low bridges at high-offset translation s and either the original seven-HH correction or one of the six saved eight-HH corrections. The width is C≥26, and z denotes the inward high-sink offset. The inputs are the [generation 9 bridge motif](https://github.com/tharunekam/math-work/blob/c1c17a47424c90e0d6bbcf0e3b19c3089584cb2f/research/math-fleet/workers/w09/runs/20261204T1900Z-labelone/REPORT.md) and the [generation 10 lower interface](https://github.com/tharunekam/math-work/blob/998114cb5f685b65ee0d76b2f8aba8d8dd9ec030/research/math-fleet/workers/w09/runs/20261204T2004Z-port-audit/REPORT.md). The accompanying Python calculation enumerates small terminal permutations and individual neutral rows. It does not run a cap solver or attempt to cover all remaining slots.

## Reducing virtual-closure symmetry

Number the physical sources 0 through 4 in the order low2, up0.0, up0.1, up2.0, up2.1. Their original six-port indices are 0,2,3,4,5. Number the physical exits 0 through 4 in the order sink, low1, down1.0, down1.1, down1.2. Their original six-port indices are 0,1,3,4,5. In this section both W and V use the normalized five-element indexing. W maps a source to an exit; V maps an exit to a source. A five-path cover closes into one circuit precisely when V composed with W is a five-cycle. A given W admits 4!=24 free virtual closures.

At z=s+10 the low2 bridge terminates immediately at the high sink. Consequently W(0)=0. The following six fixed choices of V collectively preserve **all 24 physical wirings fixing zero**.

| Parity | V(0) | V(1) | V(2) | V(3) | V(4) |
|---|---:|---:|---:|---:|---:|
| even | 4 | 1 | 2 | 0 | 3 |
| even | 4 | 2 | 1 | 3 | 0 |
| even | 4 | 3 | 0 | 2 | 1 |
| odd | 4 | 1 | 2 | 3 | 0 |
| odd | 4 | 2 | 1 | 0 | 3 |
| odd | 4 | 3 | 0 | 1 | 2 |

Every physical wiring fixing zero belongs to one or two of the six choices. Their average number of circuit encodings is 1.5 per physical solution. This six-element family has minimum cardinality among universal fixed-closure families for W(0)=0. Each closure has a fixed parity and can accept only physical wirings of that parity, because a five-cycle is even. For the even physical permutations, the 120 possible V induce only 12 distinct nonempty support sets. Exhausting singles and pairs of those sets never covers all 12 even W. The first three listed V do cover them. Applying a transposition fixing zero transfers the same lower bound to the odd parity. The certificate records each enumeration.

For arbitrary W, an even closure family of six is

```
(0,1,2,3,4)  (0,1,3,4,2)  (0,2,1,4,3)
(1,0,3,2,4)  (1,2,4,0,3)  (2,4,0,3,1)
```

Adjoin the six tuples obtained by interchanging input positions 0 and 1 in each V. These twelve preserve all 120 physical wirings, with average multiplicity 2.4. This family is also minimum. On even wirings one can normalize one member V₀ of a proposed cover to the identity by replacing every V with V∘V₀⁻¹ and W with V₀∘W. Enumerating even families of size at most five containing identity finds no cover of all 60 even W. A transposition reduces the odd-parity case to the even case. The six displayed choices attain the bound on each parity.

The circuit can use one exactly-one selector across the family. Enable the virtual arc from physical exit j to physical source k exactly when the chosen V has V(j)=k. If multiple choices yield the same component pair, aggregate their selectors. An individual V inducing a virtual self-loop on an already complete real path cannot be used. For every entire physical solution covered by the family, the condition that V∘W is a five-cycle already precludes such self-loops. Every contracted vertex must participate. Pole and degree verification apply only to real edges.

For an archived-only search at direct z=s+10, the first three even V suffice when combined with one component bit propagated across selected real arcs. Fix up0.* sources to zero, up2.* sources to one, and the low1 exit to one. The direct low2-to-sink path is separate. The allowed five-path routing criterion is exactly that low2 reaches the sink, up2.* reaches low1, and W is even, as shown in the prior five-path review. This yields a rank-free encoding of every archived-compatible physical routing.

## A mandatory mixed-parity integer pole

Subtract the entire fixed neutral core from the symbolic pole equations. The remaining high–high arcs must be neutral separately at each doubled midpoint S=a+b, with signed span d=b−a contributing 1/d. Let P=C modulo 2 be the source parity. For odd S orient the undirected pairs from parity P to the opposite parity and assign sign +1 to a selected edge that follows this orientation and −1 to one that opposes it. Write F_S for the signed flux at that pole. The six split high-path boundaries, or equivalently the five physical boundaries after cutting their bridges, give sum F_S=4. The fixed high–high edges all preserve parity.

Fix r of parity P, considered modulo 4. In the normalized orientation the span is congruent to S−2r modulo 8 for a parity-P endpoint in class r. For an endpoint in class r+2 the span is congruent to S−2r−4. Every odd d satisfies d⁻¹≡d modulo 8. If h_S is the signed flux at class r+2, pole neutrality therefore gives

```
(S−2r) F_S − 4h_S ≡ 0 (mod 8).
```

It follows that F_S is a multiple of four and h_S ≡ F_S/4 modulo 2. The same holds for its complementary class r. Reflecting the argument at the other endpoints also gives this parity on both opposite-parity residue classes. Summing over odd S proves that **each of the four residue classes modulo 4 has odd net outgoing-minus-incoming contribution from the odd-span edges**. This holds for any number of crossings and either direction.

Let Δᵣ count residual free outgoing slots minus residual free incoming slots in residue class r modulo 4. Put A=(2,−1,2,−2). For the unmodified frontier the imbalance in class r is A[(C−r) mod 4]. Indeed each Q tail a has floor((C−a)/8) nonnegative free slots of its mod-8 residue, with the analogous head count. In any one mod-4 class the Q tails and heads have the same two mod-8 residues, so the floor remainders cancel. Their respective tail/head lists in original residues 0,1,2,3 give differences of sums divided by eight of 2,−1,2,−2.

For the core receipts, let B be the high outgoing-minus-incoming counts in classes relative to s. These include the four high ends of the long bridges and all fixed HH corrections. Negative raw high offsets in the eight-HH list are still high before translation.

| Core | B₀ | B₁ | B₂ | B₃ |
|---|---:|---:|---:|---:|
| Original or 3 | 0 | 0 | −1 | 1 |
| 0, 1 or 2 | 0 | 1 | −1 | 0 |
| 4 or 5 | 0 | −1 | −1 | 2 |

Thus Δᵣ = A[(C−r) mod 4] − B[(r−s) mod 4] − [z≡r mod 4]. At z≡s+2 modulo 4, the two classes having parity P both have Δᵣ=2. For any class with even Δᵣ, its remaining contribution after deleting odd-span arcs is odd. Such a contribution comes from an odd number of same-parity edges switching between classes r and r+2. These edges have d≡2 modulo 4, lie at integer midpoints p of parity opposite r, and have odd signed half-span k=d/2.

Consequently at least one such p has an odd number of selected odd half-spans. Their reciprocal sum cannot vanish because a sum of an odd number of odd-denominator units has odd numerator in the 2-adic integers. The pole must also contain even half-spans. In fact the greatest power of 2 dividing an absolute half-span at that p must occur at least twice, by clearing denominators and reducing modulo 2. Thus the two high vertex parity classes have **nonzero cancelling contributions at that integer midpoint**.

For every supported core with z≡s+2 modulo 4, at least one mixed integer pole of parity opposite C is necessary. A second mixed pole, now of parity C, is necessary for original/core3 with C≡s modulo 4, or cores 0,1,2,4,5 with C≡s+2 modulo 4. This rules out completing the core with odd-span transfer rows and high–high rows that are separately neutral on the even and odd vertices. It is valid for unrestricted physical wiring. The formula for Δᵣ applies also when z merely shares parity with C.

## All four-crossing completions

Minimizing the number of odd-span arcs yields the theoretical minimum four, since their total source-parity-to-opposite flux is four. Four is attained by a cap exactly if it contains no reverse odd-span arc. In that case every local nonzero F_S is positive, a multiple of four and at most four, so all four crossings occur at a single odd S and form a neutral quartet of directed arcs. This covers all minimum-crossing choices, beyond any one span-45 quartet.

At direct z=s+10, the low2-to-sink path is fixed. The other four physical paths start at up strands of parity C. They end at the opposite parity, at three down strands and the high end sent to low1. The low4 splice joins two high offsets both of parity C. Each nontrivial path must use one of the four crossing arcs exactly once. Fix and cut the quartet. The parity-C sector must cover its four up entries to the four quartet tails. The opposite sector must cover the four quartet heads to the three downs and low1. Any residual cycles stay entirely inside one sector.

This gives an exact decomposition of the four-crossing branch. The two path-cover sectors have independent directed degree and cycle constraints. Their integer-midpoint charges must be matched as opposite rational vectors for a joint solution. They cannot simply be required to vanish separately, by the mixed-pole theorem. The four-port routing maps compose through the selected quartet; the resulting routing may be tested against the six archived physical maps, or left free. Caps with reverse crossings remain in the unrestricted branch. A practical search objective is to minimize the count of reverse odd-span arcs, since the total crossing count is exactly four plus twice that count.

The exact enumeration of locally compatible four-crossing seeds in the original core at (s,z)=(0,10) gives 18 distinct quartets for C=70, 67 for C=90 and 424 for C=150. It enumerates every pair-of-pairs with opposite exact rational sums at each odd S and tests the occupied slots and cycle freedom of the partial physical graph. There is one common seed at all three widths. At S=47 take (22,25),(26,21),(28,19),(46,1). Their signed spans 3,−5,−9,−45 have reciprocal sum zero. At integer p=21, take (19,23),(24,18),(27,15) with signed half-spans 2,−3,−6. The identity 1/2=1/3+1/6 cancels the odd and even half-span contributions. The two rows are mutually compatible with the fixed core and form an acyclic partial graph. They do not cover the remaining slots.

## Reproduction

Run `python triage-upper/physical_reductions.py` from the workspace root. The saved output `triage-upper/physical-reductions.json` contains the virtual permutations, exact coverage multiplicities, exhaustive cover-size checks, seed counts by odd doubled midpoint, and explicit partial arcs. No full cap is certified.
