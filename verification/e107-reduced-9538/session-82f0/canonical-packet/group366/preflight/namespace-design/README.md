# Unverified E107 namespace-closure design

Session: sess-20261211-2255-82f0

Status: **UNVERIFIED FUTURE DESIGN**. This packet contains source review only. No wrapped proof copies, Lean execution, workflow activation, full-990 claim, or repository mutation was performed. The already frozen Case373 preflight and active Case255 files were not changed.

The pinned Lean implementation prefixes the complete non-root declaration name with the current namespace. Consequently, a proposed wrapper named E107ClosureLeafXX would give the original OMA.solution declaration the distinct name E107ClosureLeafXX.OMA.solution. Reference lookup checks complete declarations in surrounding namespaces and then the exact global name, so merely creating a nested OMA namespace does not hide the imported canonical OMA.R_… API. This is an implementation-based prediction, not elaboration acceptance.

The two completely inspected full-packet representatives are leaf05 (case255) and leaf12 (cases373–375). Both contain only private tables/blocks and the public OMA.solution declaration, with no namespace/open/export/_root_ commands. All36 identical export names and the52-source/51-edge coverage come from the previously authenticated immutable metadata; this review does not claim to have reread all17.2MB of proof sources.

Original imports, original data/proof tokens and credit blocks must remain exact. A wrapper changes declaration names and the elaboration environment, so fresh strict compilation, independent kernel replay, exact public-type checking and axiom audits are necessary for every wrapped leaf. The original isolated stock checks remain mandatory and separate. The final assembly must apply the16 reducer mains to all36 unique leaf results and independently check the exact canonical H2 without any residual range premise. No such assembly has been generated or checked.

The smallest leaf is leaf05 (4,055 original bytes). The second-smallest metadata entry is leaf18 (70,560 bytes), whose body was not fetched in this review. A one-leaf wrapper checks naming and resolution; a separate module importing two distinct wrapped leaves is needed to check the original collision is actually removed. Any future smoke still needs its own fresh ownership/review authorization.

## Contents

- namespace-closure-design.json: exact input/source bindings,36 proposed unique export names, inference boundary, copy rules, future gates and limitations.
- review_namespace_design.py: read-only metadata/source reproducer; emits JSON only.
- primary/: unchanged compiler implementation files at Lean commit819816b2e0a3bf405af45ae5c7af2491d8f5bee6, each authenticated by Git blob hash. These are reference sources, not modified mathematical proof copies.
- staging-manifest.json: hashes of this frozen evidence set.

No stock size, runtime, memory or final publication acceptance is asserted. All original source authors and contributors retain their attribution.
