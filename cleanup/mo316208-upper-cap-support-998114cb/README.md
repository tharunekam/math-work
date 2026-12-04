# MO316208 upper-cap completion support

This work continues the existing W09 construction from immutable checkpoint `998114cb5f685b65ee0d76b2f8aba8d8dd9ec030`. Original theorem ownership and publication remain with that existing problem lane. The exact canonical theorem is still open.

## Verified mathematical progress

Two separately implemented exact searches exclude every completion of the fixed forward eleven-edge motif with upper map `[0,1,3,4,2,5]` for `26 <= C <= 58`. Both cover all 1,870 compatible translation-and-sink choices. This is a finite computational theorem about that specified cap family, not a Lean receipt or the all-n conjecture.

The independent parity calculation also shows that any four-bridge Q7 cap with two low-to-high and two high-to-low edges, one high sink and no high source must have `C >= 43`. A written proof and separately computed exact certificates are retained. The fixed motif requires its translation and sink offset to have the parity of C.

`triage-upper/STRUCTURE.md` gives the all-modulus additive degree lattice and classifies the unique minimal seven-HH correction plus the six next eight-HH corrections of the same four fixed bridges. These are mathematical construction lemmas; none supplies a complete cap.

## Replay and construction

`cap_replay_review.py` independently checks symbolic residues, directed slots, the six terminal routes, and all 48 full finite permutations for a supplied candidate. Its pinned lower certificate input is preserved byte-for-byte. Low4's incoming and outgoing roles are explicitly separate during the upper routing check. Complete sizes range from C+38 through C+85. Mixed extension and Lean integration remain necessary; for C>91 the finite-prefix coverage must also be reconciled.

The compact `cap-search/arc_search.py` represents every admissible HH arc, exact congruences whose combined modulus exceeds the possible residue numerator, and the complete path constraints. A separate model review verifies the arithmetic and contraction. The solver is a candidate finder; its negative and timeout outputs are diagnostics. The only positive finish condition is independent exact replay followed by full formal integration.

## Actual search outcomes

- Two small all-row candidates were infeasible numerically; these are explicitly not new formal exclusions.
- Larger all-row models were stopped or killed as recorded in `cap-search/large-row-attempts.json`.
- The compact original-motif models at `(C,s,z)=(70,0,0)` and `(90,0,0)` each reached the 60-second solver budget without an incumbent.
- Separately checkable local-support certificates exist for `(C,s,z)=(C,C mod2,C mod2)` at every C=62..91; these do not combine into a global cap.

No complete neutral upper cap, complete Lean solution, official submission, upstream acceptance, or prize is claimed. The next construction step is the six minimal alternative corrections of the same four bridges, retaining the fixed lower menu and original publisher.

## Alternative-core continuation

The independent unrestricted correction enumeration confirms counts0,0,1,6 for5,6,7,8 HH edges correcting the four fixed long bridges. In the compact search, C70/core1/s0/z0 and C70/core4/s8/z2 returned numerical infeasibility. C90/core0/s4/z0 reached90s without a candidate. These solver negatives remain diagnostic. The actual receipts bind the exact source and correction inputs. Candidate validation exceptions now leave explicit failure receipts.

The archived lower menus also admit additional upper maps; their exact30-map census and corresponding witness replay are being prepared. Broadening the map choice will preserve the canonical theorem and the same four low slots.
