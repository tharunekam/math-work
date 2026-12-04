# Independent review of the contiguous bounded-search extension

**Pre-execution source/configuration review: PASS. Archive and coverage
review is pending completed outputs.** Reviewer: `/root/local_toolchain`.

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
probable-prime work needs to be repeated. Archive receipt and replay
findings will be recorded separately when stable outputs are available.

No source or parameter defect was found. This source review authorizes no
claim that the requested extension has already completed, that its
endpoints are excluded, or that the full Erdős 647 problem is solved.
