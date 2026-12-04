# Shar's A271648 permutation-count conjecture

The original conjecture is proved for every natural number $n\ge2$. Let $a(n)$ count the permutations of $2n+3$ elements containing an arbitrary subsequence with relative order $21\oplus\cdots\oplus21$, with $n$ summands. Each host permutation contributes once, regardless of its number of occurrences. Then

$$
3a(n)=32n^6+96n^5+80n^4+16n^3+38n^2+59n+39.
$$

The complete proof passed Lean 4.33.1 at commit `c9bafbb831b5eb0adb62ffe226c86226cb043596`. Its compiler, separate axiom audit, and isolated runner exited zero. The five audited conclusions, including the complete theorem, use only `propext`, `Classical.choice`, and `Quot.sound`. [Compiler run](https://github.com/tharunekam/math-work/actions/runs/47434399053) · [Full-target receipt](evidence/ci7-standalone/research-receipt.json) · [Raw axiom reports](evidence/ci7-standalone/audit.messages.jsonl)

## Read and verify the result

- [Written proof](PROOF.md): the unique event-word encoding, recognition of occurrences, transfer matrix, and all-index recurrence argument.
- [Frozen source statement](lean/Statement.lean): the literal finite set of host permutations and its cardinality.
- [Complete standalone Lean proof](lean/A271648Standalone.lean): 227,734 bytes, importing only Mathlib, with `main : OeisA271648.SourceConjecture`.
- [Source-fidelity review](SOURCE-FIDELITY.md) and [assembly review](ASSEMBLY_REVIEW.md): comparisons with the source and the actual checked bytes, with contributor roles disclosed.
- [Evidence index](evidence/VERIFICATION.json): original CI ZIPs, source and member digests, exact runs, jobs, and artifacts. The original downloaded ZIPs preserve all compiler inputs and outputs.
- [Publication status](PUBLICATION.md): the exact upstream registration dependency and coordination record.

The proof identifies each eligible permutation with a unique uncolored event word. Determinization removes the multiplicity of choices of an occurrence. A graph with 370 states, 1,669 nonzero weighted arcs, and two accepting states counts those words. Its seventh forward difference vanishes on all 370 coordinates from index two; the transfer operator propagates that identity to every later index. Seven initial values determine the displayed sextic. [Proof and reproducible calculation](PROOF.md)

The source count is defined independently of the formula or the OEIS table. Direct enumeration at $n=0,1,2,3$ gives $6,119,2279,18042$. The displayed polynomial gives $13,120,2279,18042$, so the range $n\ge2$ is essential. [Direct enumeration](independent/brute-counts.log) · [Original OEIS conjecture](https://oeis.org/A271648)

## Reproduction

The pinned environment is Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, and Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The archived dependency manifest and package revisions bind the environment. The [workflow](../../../.github/workflows/a271648-check.yml) stages exact hashed sources, runs Lean offline in an isolated container, and records the complete theorem's transitive axioms.

`python build_standalone.py --check` verifies deterministic assembly. `python transfer.py` and `python independent_check.py` independently reproduce the finite integer computation. The direct C++ enumerator in `independent/` checks the literal subsequence definition. These calculations supplement the complete kernel proof; the proof does not assume their output.

This is AI-assisted mathematical work authored through the `tharunekam` account, with separate proof construction and review tasks. The research verification establishes the frozen source theorem. The canonical project's corrected-target registration, official check, and acceptance have separate records and remain pending. The earlier accepted refutation of the catalogue's generating-function/recurrence conjunction and its authors' credit are preserved. [Upstream routing](PUBLICATION.md)
