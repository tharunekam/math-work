# The 67 four-crossing quartets at width 90

Fix the original eleven-edge core, translation zero, the bulk pattern Q and high sink 10 as in exact-tile-C90-proof.md. Suppose the remaining high-to-high edges consist of four even-tail, odd-head arcs at a common doubled midpoint S, together with signed integral dilates and translates of T=(2,−3,−6), G=(1,−2,−3,−6), H=(−6,7,14,−21) and, optionally, K=(3,−4,−12). Require the four crossing arcs to have zero total reciprocal difference. **None of the 67 possible quartets permits an exact cover of the remaining directed degree slots.** The conclusion holds with K present. It applies to every routing at these pins.

Each candidate crossing arc a→b has common sum a+b=S and weight 1/(b−a). Its endpoints must be free before the quartet. At each odd S the producer enumerates all triples of distinct eligible arcs and looks up the required fourth weight, taking it only if its index exceeds the preceding three. Weights are pairwise distinct at fixed S because b−a=S−2a. The independent checker instead tests all four-element sets directly using rational arithmetic. Both methods give exactly the same 67 quartets.

For any quartet, delete its directed slots. A shape tile of center p and nonzero signed scale k uses p−kd→p+kd for each listed d. Every endpoint lies in [0,99], so 2|k| max|d|≤99. At every proof node the recorded slot must still be free. For each shape and scale, the checker obtains every possible incident tile by choosing an element d and solving for p from that slot. It verifies the exact surviving options, follows one child for every option, and checks that the whole tree is consumed. A leaf has no tile covering its required slot. Induction over the finite tree then excludes every exact cover. The checker derives its initial slots independently as the complement of already occupied bulk slots.

| Shape library | Quartets excluded | Total tree nodes | Largest tree |
|---|---:|---:|---:|
| T, G, H | 67 | 153 | 11 |
| T, G, H, K | 67 | 513 | 26 |

At S=47 the quartet is 22→25, 26→21, 28→19, 46→1. With K included there are 574 initially legal placements. Outgoing 1 forces G(37,−6). Outgoing 2 can then use either K(26,−2) or T(32,−5). Both branches force T(24,−3) at outgoing 6. The first branch leaves no tile for outgoing 17, and the second leaves no tile for incoming 3. This is the six-node proof, including both leaves.

The calculations use no connectivity or routing pruning. Bulk patterns, cores, widths, additional crossing groups and integer-midpoint tile libraries outside the stated hypotheses are separate cases. The unrestricted MO316208 cap problem remains open here.

Run `python -B cap-review/exact-tile-C90-all-verify.py` to independently replay both complete families. The input trees are exact-tile-C90-all.json and exact-tile-C90-all-K.json. The first file also records the separate six-node S=47 proof.
