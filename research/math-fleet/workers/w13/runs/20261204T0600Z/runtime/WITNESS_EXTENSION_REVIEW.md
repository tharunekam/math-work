# Independent review of the contiguous bounded-search extension

**PASS: source/configuration, all 11 saved archives, integer coverage replay,
and correct stop semantics.** Reviewer: `/root/local_toolchain`.

This is a bounded continuation of the previously reviewed 2^24-multiplier
search. The first search's source and result files remain unchanged.

## Exact source and parameter binding

| Artifact | SHA-256 |
| --- | --- |
| `analysis/search/run_chunks.py` | `87e22c2f936971213ad30ae70f4e8c073ae2786a3f9b9ce4b73dc358e196d8af` |
| `analysis/search/chunk_extension_config.json` | `3ab61591eec78d47e7d4248b0d9f7e3f21a81cffa858edff7e777dcc00e56fc4` |
| Frozen helper `analysis/search/run_search.py` | `8b1a9db412a519fe28b948391443e56b2f8a7c88125ae7a07c16c112279243c0` |

The runner verifies both source hashes against the configuration before
beginning, and rechecks both source files plus the exact input-config bytes
after every completed chunk. Every request, summary, and receipt carries
all three hashes. The observed factor-program version is an in-memory
environment observation; it does not alter the archived input-config bytes
or the meaning of their hash.

The runner defines its own `inspect_candidate(index, t_start, ...)` and
uses the parameterized start for both the candidate multiplier and endpoint.
It does not call the original `inspect_candidate` or use its fixed global
`T_START`. The imported arithmetic helpers retain their previously reviewed
source bytes and act on the explicit input multiplier.

## Interval

| Quantity | Value |
| --- | ---: |
| Previously completed final multiplier | 2775002775019552218 |
| Extension's first multiplier | 2775002775019552219 |
| Requested chunks | 64 |
| Multipliers per chunk | 16,777,216 |
| Requested extension multipliers | 1,073,741,824 |
| Requested final multiplier, inclusive | 2775002776093294042 |
| Extension's first endpoint | 1000000000006045837638840 |
| Requested final endpoint | 1000000000392979440975120 |

These were independently recomputed with Python integer arithmetic. Chunk
i begins at `extension_start + i*2^24` and ends one less than the next
chunk's start. The requested 64 chunks therefore have no gap or overlap.
They extend the original sample by exactly one adjacent multiplier block.
If all are completed, the combined 65 chunks contain 1,090,519,040
multiples of 360360. This is not an assertion about every integer between
the endpoint values.

## Certificates and stop conditions

The modular sieve, fixed residue rules, and explicit divisor construction
match the independently reviewed initial search. All endpoint arithmetic
remains in Python integers. NumPy stores only the Boolean coverage mask
and indices, converted to Python integers before constructing endpoints.
The parameterized version recomputes the strict square bound for every
chunk and checks that the modular inverses are correct.

As in the initial run, probable-prime values are exploratory. A post-sieve
endpoint is rejected only after constructing and validating more than
k+2 distinct positive divisors of n−k. An unresolved or all-eight-PRP
candidate causes the affected chunk to be archived and then stops the
outer loop; later chunks are not examined. Completing other candidates
in that already scheduled chunk preserves a complete chunk record.

The final success status is reachable only by exhausting the requested
chunk loop without an unresolved candidate or storage stop. Partial
results use a separate status and count only saved archives. The
configured 36 MiB output cap is checked before each archive is written;
a storage stop cannot cause an unsaved chunk to enter the completed
coverage total.

## Archive integrity

Each archive contains the request, fixed rules, stage counts, all ordered
modular rules, exact sieve survivors, all candidate records, remaining
candidates, summary, receipt, and a SHA-256 manifest of the other members.
Only explicit regular-file members with fixed relative names are created.
The tar writer and gzip writer close before the archive bytes are returned,
hashed, or persisted. Temporary-file replacement occurs before the index
record is appended and flushed. Thus an indexed completed chunk refers
to a closed, fully written archive. The index also binds the summary and
receipt byte hashes, archive hash, and archive byte size.

The run's final manifest covers the config, all archived chunks, index,
progress/summary, and receipt. The archive members contain all arithmetic
certificates necessary for an independent replay; no factorization or
probable-prime work needs to be repeated.

## Observed completed scope and independent replay

The frozen run stopped at chunk 010, its first affected chunk. Chunks
000–010 cover exactly 184,549,376 multipliers, ending at
`t=2775002775204101594`. No archive for a later index was present. The
run status remains `STOPPED_ON_UNRESOLVED_CANDIDATE`.

The independent replay used only Python's standard library and the earlier
independent review's hand-derived affine form tables. It did not import
the search runner, invoke a factorizer, or test any cofactor for primality.
It recomputed every archive/member hash, every ordered rule's first count,
all survivor lists, all stage totals, and all explicit divisors.

| Component | Independently checked count |
| --- | ---: |
| Saved adjacent chunks | 11 |
| Ordered modular rules | 575,168 |
| Congruence rejections, including fixed classes | 184,547,803 |
| Sieve survivors | 1,573 |
| Explicit divisor rejections in the frozen run | 1,572 |
| Individually checked explicit divisor entries | 47,160 |
| Archived unresolved candidates | 1 |

The checker returned exit 0 in 27.657792383004562 seconds. The total
archive bytes were 3,937,117; all output files together occupied 3,956,719
bytes, below the 36 MiB cap.

| Artifact | SHA-256 |
| --- | --- |
| Frozen run manifest | `a5fd24ec1d7df738e47ffdc4a1d52ec86a19d876f27d0af5a9b937a291b8eb3b` |
| Frozen run summary | `9947958bb2e2f8e68d903d20f8cd42d04d5f5257c838b562ee88cc626885dd22` |
| Frozen run receipt | `dcb71c1b9c6f432004e3bf4423071009e016dcfd7067cac0fd3c682e91c358fe` |
| Independent replay script | `4870ea4c6f8c282c63ef8cee249582431a82e661c3a5915a793cf4be91f1cb91` |
| Independent replay receipt | `84667d313e2a604cb63dc39000632294fb6562658f7785753cf1c61c643d02e5` |

The individual archive hashes, coverage subtotals, source bindings, and
exact command are preserved in `WITNESS_EXTENSION_REVIEW.json`.

## Separate resolution of the archived candidate

The only unresolved archived endpoint was `n=1000000000067669741059920`,
`t=2775002775190558722`. The standalone follow-up certificate SHA-256 is
`643ec65368cb097118898cd31e89a78aebfc5948904741c14c2a380347cafe04`.
Its archive hash equals the actual chunk-010 bytes, and its endpoint is
the unique entry in that archive's `remaining_candidates.json`.

At k=5, the predecessor m=n−5 is divisible by 155. I independently
checked all eight listed distinct positive divisors, the equality of
the listed complements to `m/d` for d in {1,5,31,155}, and `155²<m`.
Since 8>5+2, this separate certificate rejects the remaining endpoint
without using any probable-prime assertion. The original archived stop
is unchanged, and the remaining 53 requested chunks have not been
silently included in this result.

Thus all 184,549,376 multipliers of this completed extension prefix are
excluded by exact arithmetic after the separate follow-up. Together with
the initial search, this covers 201,326,592 consecutive **multipliers**
of 360360. The single-endpoint formal proof and its checked scope are
reviewed in `STOPPED_CANDIDATE_LEAN_REVIEW.md`. The interval-wide replay
is computational, not Lean verification or a solution of Erdős 647.
