# Spanning H3 prefix-only diagnostic

This is an independent source repair review, not an ownership claim or a publication packet. It preserves the original author W402 and existing fleet attribution. The last stock replay (48441873532, job 148795396735) timed out after reporting scope, cardinality and inference errors. Its actual JSON verdict is in receipt.json. No new Lean invocation has been run.

The first Capacity section omitted explicit inclusion of its Restrictions hypothesis, unlike the second section. This explains missing rules and downstream argument shifts. The two spanning lemmas now explicitly use the diagram-size finite domain and separate the cardinality inequality from the map cardinality rewrite. The memoized soundness conclusion explicitly supplies its state type and uses classical double-negation elimination. These are proposed elaboration repairs, not confirmed proof repairs.

Run `python3 reproduce.py /path/to/exact/prior/H3.lean` to verify the transformation. With the pinned Lean environment and verified R2 prerequisite available, run `lake env lean -j1 -DElab.async=false PrefixDiagnostic.lean` (or the corresponding canonical LEAN_PATH invocation). This omits the expensive spanning certificate only in a separate diagnostic file and audits five core lemmas. Only after this passes should Candidate.lean be tested with the unmodified upstream tools/check.sh on the exact target path. Candidate.lean preserves every byte from the Spanning21 namespace through the final registered theorem. No change to checker, trust contract or certificate is made.

Historical stock command: OMA_FC=/d/a/math-work/math-work/formal bash tools/check.sh proofs/Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H1.R1.H1.R2.H3.lean /d/a/math-work/math-work/result/check-3/verdict.json

New proof is not accepted; no new axiom verdict or exit status. Do not submit this candidate or the diagnostic as a proof before stock acceptance and ownership/priority reconciliation.
