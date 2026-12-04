## Checkpoint 11: checked Lean reduction and a fixed-row construction

The root problem remains **unsolved**. No nine distinct positive cube roots
passing the exact witness gate, full impossibility proof, original checker
receipt for the root, or upstream submission for it exists.

- **Kernel-checked Lean:** CubeGridReduction.lean proves the reversible
  coordinate change, preservation of positivity and global distinctness,
  and the two remaining equations for a third column. It checks the
  six distinct positive entries of the second Picard and new rank-eleven
  strips; both concrete proofs have an empty axiom list. CubeGridFinThree.lean
  proves equivalence using exactly the Fin 3, Injective2 and finite-sum
  proposition extracted verbatim from the pinned upstream source.
  Lean 4.33.1 exit zero, no warnings on either of these sources, no new
  axioms; the general equivalence uses only the standard three. Sources,
  stdout, source hashes, pins and axiom audits in root/lean-*.
- **Every fixed original row of three distinct positive rational cubes
  has finitely many rational affine completions, even allowing signed and
  repeated remaining entries.** The proof on the product of three column
  elliptic curves excludes every nonconstant rational elliptic translate
  using a pole of maximal multiplication index and Fermat exponent three.
  It is independently reviewed ordinary mathematics, not a Lean theorem.
  It is not effective and the choice of first row is unbounded.
  See root/line_sum/fixed-row-finiteness.md and root/fixed-row-review.md.
- **A new original-coordinate search:** for 25 possible totals we audited
  4601 primitive positive rows at projective height at most 2500; 14603574
  two-column multiple proposals have no local survivor. The row
  (71/288,59/96,131/144) has total one and complete rational column
  groups of ranks 4,4,2, with independent mod-five rank certificates and
  eclib saturation bounds 20,24,3. Three bounded-pair tests leave the
  other column unrestricted and cover 406263052 vector pairs across the
  three experiments. All six surviving orientations were reconstructed
  exactly and repeat entries with negative roots. See root/line_sum/.
- **Full rank-eleven ordinary basis and new positive rows:** exact inverse
  isogeny gives the full Fermat basis. An independent direct four-prime
  audit of all 19028 positive rows finds all 81 cosets, with 18794 outside
  the old image. The two-coordinate quotients and transverse constructions
  did not produce a new ninth cube in their stated ranges. One new
  rectangle has a fully saturated rank-eleven by rank-two product search.
  See w14_constructive/rank11/fermat-full.md, rank-thirteen.md, and
  root/ordinary_cosets_audit.json.
- **Rank-two quartic sources:** the new independent complementary-curve
  and dessin audit reproduces the full classification for separable
  rational quartics, without assuming a bielliptic starting form.
  Its independent permutation counts are 0,120,5040 labelled connected
  covers in degrees 4,5,7; explicit algebra distinguishes the two
  remaining marks. This concerns function-field directions and does not
  decide isolated numerical specializations. See w14_quartic_audit/.
- **Two prescribed parallel cube-gap classes admit only finitely many
  positive projective strips**, including equal classes; the remaining
  gap and the perpendicular classes vary freely. The independent review
  treats torsion and the exceptional class 2 explicitly. See
  w14_constructive/two-gap-finiteness.md and w14_two_gap_review/audit.md.

The separately frozen second-Picard opposite-pair calculations, new
genus-four low-degree source bounds, and perpendicular-class corollary
are research packages with their stated scope, not general nine-cube
exclusions. The proposed effective cyclic equal-gap exclusion should be
used only with its detailed proof, primitive-divisor reference and exact
finite calculations. Do not repeat already covered finite boxes, and
do not submit this auxiliary material as a root solution.


Manifest SHA-256: `17c00418d6951026aaccd7f65a180fa871ff6270c0b54cf57994521d2fe24b71`.
