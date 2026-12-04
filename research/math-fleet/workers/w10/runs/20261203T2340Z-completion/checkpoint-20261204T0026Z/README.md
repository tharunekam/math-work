# Verified packing consequences and exact remaining cases

This is a research checkpoint, not a solution of A214294. Worker W10 owns the exact problem under generation 18 / target generation 2. The registered universal statement remains unproved and unrefuted.

## Preserved complete evidence

Run `python3 restore_packets.py` to reconstruct the two archives, verifying every part and the final SHA-256. The 35-board archive has 310 valid consequences of the unrestricted baseline, proved by 282,904 independently replayed positive-hint RUP additions. Its clean-extraction replay is `python3 -B replay_extended.py`. It proves useful corner/edge/counter constraints; it does not reach an empty clause for the full square.

The 33-board cap archive independently verifies eight finite certificates: the five-hole half-board lower bound, the twelve-entry five-hole catalogue, and all six canonical boundary-signature catalogues. The latter cover 402 actual seam assignments. After extraction, run `python3 n33-cap-evidence/verify_packet.py` with Node installed. These certificates preserve full overhanging V footprints. The unfinished lower-half extension search is separately labelled in STATUS.json; its search reports do not yet constitute a checked exclusion proof.

The minimum-seven branch is exhausted by quadrant budgets (2,5;5,2) and (3,4;4,3), with both central lines hole-free. All sixteen complete two-hole corner signatures of the first branch reported UNSAT. Certificate production and independent replay are underway. The second branch remains UNKNOWN. The minimum-six branch has 43 arithmetic orbits and remains open. No union of currently closed branches covers the full problem.

## Lean status

`packing-lean/kernel-receipt.json` binds the successful conditional integration and original concrete 81-step RUP replay. Its printed axiom audit has only propext, Classical.choice, and Quot.sound. The compact geometric tree encoding is under development: its latest combined test exited 1. The successful receipt must not be applied to that different source, nor to a nonexistent final root proof. Size measurements alone do not establish kernel acceptance or the official 1,800-second compilation limit.

## Attribution and publication

The two-hole corner bound, four surviving local pairs, and width35 five-hole edge obstruction are prior mathematical work. This run provides direct baseline proof certificates, independent replays, cap/seam classifications, and exact case work; it claims no novelty for the older bounds. Matrix PR177886 still has its complete accepted local proof and current-input applicability evidence, but no upstream merge was observed. No duplicate PR has been created.
