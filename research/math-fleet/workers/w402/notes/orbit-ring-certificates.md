# Smaller certificates for the order-18 cycle threshold

For a graph containing a named 16-cycle, each row specifies some additional edges. It rules out any graph containing these edges subject to the two marked degree bounds. If a previously proved row uses fewer edges, it applies as soon as those edges appear. A permutation fixing both marked positions and preserving the original ring supplies another embedding of the same row.

When a row immediately forces a 4- or 8-cycle, the search removes extra chords one at a time while retaining a valid terminal proof. An internal row retains just the chords appearing in its cycle witnesses or required by its earlier-row applications. The finite verifier checks all edges again in these smaller diagrams. Its checks permit arbitrary exempt neighbor names of cardinality below the required degree, as in `shortRowValid`.

| Measure | Original certificate | Reduced certificate |
| --- | ---: | ---: |
| Marked cases | 27 | 27 |
| Rows | 335,421 | 128,236 |
| Candidate new edges checked | 5,009,243 | 1,900,924 |
| Rows at order 18 with both marks off the ring | 28,727 | 3,060 |

The reduced certificates establish each of their 1,900,924 continuations with 632,492 explicit squares, 1,118,355 explicit eight-cycles, 144,486 earlier diagrams with the original numbering, and 5,591 explicit mark-preserving embeddings. The already registered Lean checker handles both kinds of earlier diagram. These counts and file hashes come from independent finite verification. A complete Lean replay of the reduced certificates is pending.

`node search/orbit_ring_rows.mjs certificates` reproduces all numerical files. An optional final argument such as `18-16-17` selects one marked case.
