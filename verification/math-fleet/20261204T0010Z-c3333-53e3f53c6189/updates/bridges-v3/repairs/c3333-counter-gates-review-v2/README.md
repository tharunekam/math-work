# Counter gate proof repair V2

This is a proof-only repair of the four failing bodies from actual hosted run 47255646826. All six theorem statements, seven/fourteen exact CNF gate clauses, definitions and axiom reports are unchanged. The original source, manifest, emitted truth tables and actual compiler failures remain archived. The new source is uncompiled until the next genuine hosted Lean result.

The CNF Boolean proofs first transport Array.all to List.all using the exact Lean standard-library theorem, then perform the original finite Boolean checks. The arithmetic proofs rewrite the two established output equalities and evaluate only the input Boolean cases. No native_decide, external oracle or added axiom is used.

Scope remains primitive half/full gates only. No complete counter-network, target theorem, official acceptance or publication readiness is claimed.
