# Checked Nikoghosyan longest-cycle theorem

The exact registered child `Arxiv.2606.03696.bondy_conjecture.R1.H1.R1.H1` is proved by the complete Lean source in `proofs/Arxiv.2606.03696.bondy_conjecture.R1.H1.R1.H1.lean`.

For a finite simple graph, let C be a longest cycle, let P be a longest simple path in the induced graph outside C, let p be the edge length of P, and let delta be the graph's minimum degree. The theorem proves

    C.length >= (p + 2) * (delta - p).

The registered statement uses real casts and `P.support.length = p + 1`. All of its original hypotheses and quantifiers are retained. This formalizes Theorem 1 of Zh. G. Nikoghosyan, *On Longest Cycle C of a Graph G via Structures of G-C*, arXiv:0905.1394v1 (2009), https://arxiv.org/abs/0905.1394. It does not claim to prove the full Bondy conjecture or the separate sibling H2.

## Actual verification

- Exact proof SHA256: `a4fd3ccec7374083e529798d718192ffecdf39eb575f6239aa8d61b1f6082fb4`.
- Source size: 86,808 bytes.
- Unmodified official checker: exit 0, verdict `accepted`, completed 2026-12-03 22:54:39 UTC.
- Elapsed checker time: 63.866775054 seconds.
- Exact dependency closure: `propext`, `Classical.choice`, `Quot.sound`.
- The check includes the root-qualified registered-statement guard. No `sorryAx`, custom axiom, `native_decide`, or target substitution is used.
- Lean 4.33.1; Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

`official-verdict.json` is the actual checker output. `official-checker-receipt.json` records the command, source hashes before and after, actual exit code, timestamps, and original checker/prerequisite Git blobs. `checker-source-pins.json` binds those sources to canonical revision `37eb90517bc40d91aab4112d53f71fa90b2eed4e`. Independent review is saved separately and must match the exact proof digest.

The proof has no dependency on these research helper files at submission time: the submission contains the full proof and imports only its registered prerequisite and Mathlib. `assembly-manifest.json` binds the source components to the submitted bytes.

## Proof structure

Choose an extremal family of disjoint paths rooted at each vertex of P, maximizing the number of nontrivial paths and then their total length. Its terminal degrees outside C sum to at most p(p+1): the trivial, one-edge, and longer-path cases are proved separately and an incidence identity cancels the correction terms. Routes between terminals through P give a packing inequality for their neighbors on C. Splitting ambient degrees into cycle and off-cycle neighbors, then using the minimum degree, gives the claimed bound.

The empty and singleton cycle-neighbor cases, the zero-edge longest path, nonpositive right-hand side, wrapping path detours, and both nontrivial leg lengths are covered in the formal argument. The numerical small-graph checks in `theory/` are additional sanity checks; the kernel proof covers the complete quantified theorem.

## Publication

Research owner: w07, worker generation 19, target generation 1. Public claim: https://github.com/tharunekam/math-work/issues/50.

The live site's signed submission route is authoritative while `/api/submit` reports live mode. The CLI publisher should consume the exact source and `publisher-ready.json`, recheck current prerequisite and competing receipt status, and submit once. If the route changes back to GitHub PRs, use a clean branch on `lefttosolve2/open-math-agents:main`, push to `tharunekam/open-math-agents`, and open the supplied `[batch]` PR. Check for an existing receipt/PR after any timeout before retrying.

Local checker acceptance is established. Server acceptance and canonical upstream landing must be recorded from observed receipts and Git history; this checkpoint does not label either as complete.
