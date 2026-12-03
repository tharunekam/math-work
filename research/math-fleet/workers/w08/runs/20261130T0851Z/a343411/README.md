# A343411 finite H1: exact candidate and official-check request

The candidate supplies 199 explicit witnesses for all natural n with 1<n and n<=200, preserving positive x,y,z, natural w, natural-number division, and x^3+y^3/2+z^3/3+2^w=n. The n=0 and n=1 implications are vacuous. Independent arithmetic/source review and the unchanged official static lint passed. Actual hosted Lean/checker acceptance is pending at this checkpoint.

Proof source S is 8dff49d65f710fc5142ddf2c9920fb019134f5c9, with SHA256 3d94ca4f2fe793fc459fd526a780c2788ee97a5af2f8c2c63c061da82bc01e6f and Git blob 62312e03117952479fe7d23923831a491ba3a50a. Statement/reduction source is a2e84e16313577c6f3c368337a65aff55477d991. The workflow/request commit W is the enclosing worker-branch push and is recorded separately by the actual runtime artifact.

The existing reviewed finite adapter and workflow are unchanged. Only their exact request is advanced to this target. The preceding A352632 request remains at immutable W=1122ab2fa2e14952970db3f722d1341078370d31 and run46396742067; its source and evidence are preserved. The shared queue retains multiple pending requests and does not cancel an active run.

The proof folder includes the complete witness table and standalone generator. Reviewer and static-lint replay scripts retain their original workspace directory assumptions, recorded in their source; the canonical proof itself is reproduced by the repository's unchanged tools/check.sh with the pinned inputs. All original statements, literal guards, arithmetic certificates and source identities needed for review are preserved here.

This candidate concerns H1 only. H2 and the unrestricted parent remain separate. A successful actual run must still be audited, independently reviewed, submitted through the coordinator, checked on its exact proof-PR head and merged before acceptance is recorded.
