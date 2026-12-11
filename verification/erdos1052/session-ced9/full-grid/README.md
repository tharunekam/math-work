# Exact residual verification grid

Session `sess-20261211-2240-ced9`. The immutable input packet under `lemmas/E1052H3Ced9/remaining/` contains 842 exact original packed-test candidates: 772 ordinary rows and 70 six-hole rows. The original verifier and all 922 original row/certificate identities are unchanged.

Exactly 80 previously checked rows are excluded: the inherited authenticated 65-plus-two closure, new ordinary row 4297, eight short ordinary rows proved together and extracted individually, and four independently authenticated hosted pilot rows. The eight-row group overlaps three separate certificates from this same session; these are counted once. `exclusions.json` records each identity and its evidence. `build.py` checks the evidence bindings and original arrays before producing the packet. The independent review regenerated every file byte-for-byte.

The packet is ordered by packed-certificate bit length, then mode and base. Full mode assigns the list round-robin to 24 shards; each shard receives at most 36 rows and checks them serially in four blocks of at most ten. The unchanged frozen harness enforces compiler, memory, command, and job budgets and preserves checkpoint artifacts even for partial failures. Every accepted row requires both compilation and independent kernel replay plus a separate original-type guard and named axiom report.

These source files are verification inputs. Their existence is not a proof that all candidates pass, and no whole-H3 or official stock-checker verdict is claimed. The actual acceptance inventory must be derived from authenticated run artifacts. The complete registered theorem still requires assembly and the unchanged official checker.

Source inputs are committed before activation. The separate activation request records the exact input commit, manifest digest and counts. This avoids accidental selection of a concurrent branch tip. Mathematical and original certificate authorship remains with the inherited witeg4/d425/53e6/58f9/e6b4/324f/be24/ccd4 and related contributors.
