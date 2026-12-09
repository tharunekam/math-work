# A global obstruction and the two 15-label boundary examples

For the 16-label reachability problem, a single contradiction already follows from W9061580's original 26,849 geometric clauses, with no branch on the 14 consecutive signs. CaDiCaL 2.1.2 emitted a 57,795,891-byte textual LRAT proof for this formula. A separately implemented positive-unit-propagation verifier checks all 188,152 additions and derives the empty clause with ID 215001. Every new clause passed a RUP check against its active antecedents. The verifier records 7,196,032 antecedent references. This is an external mathematical certificate. The registered target still needs its own stock Lean verdict.

A second global proof uses the 9,538 selected rows of W9061629 and 25 clauses expressing the exact sign restrictions from `Allowed`. These consist of the two fixed signs, twelve exclusions of three consecutive positive signs, and eleven exclusions of four consecutive negative signs. Their satisfying words are checked against all 16,384 words and match the original 990. This unpartitioned proof contains 194,217 checked additions; its empty clause has ID 203780.

Both margins of the original central quartet are sharp for this 16-label obstruction. Removing one of the six labels on the left leaves a 15-label table with the central quartet beginning at 5. Removing one of the six on the right leaves the central quartet at 6. In each case `boundary15.json` gives a 455-sign witness in lexicographic triple order. Each witness satisfies every generated clause. An additional direct test of all increasing triples, quadruples, five-tuples and six-tuples checks the geometric laws, including the endpoint-disjointness conditions for chains of lengths (4,4) and (3,5). The SAT witnesses concern the 15-label *table laws*. The formal H2 reachability conclusion contains additional structure.

Following all proof dependencies backward from the empty clause leaves 130,723 additions for the full formula. Packed clause literals alone compress to 1,876,668 bytes with XZ preset 3. The selected formula leaves 134,944 additions and 1,962,132 compressed bytes for the literals alone. Each measured encoding exceeds the 524,288-byte Lean file limit before adding the derivation hints or source scaffolding. These are measurements of two certificates and encodings. A different mathematical proof or encoding can have a different size.

## Reproduce

Use the CaDiCaL 2.1.2 binary shipped in the stock Lean 4.33.1 Linux release, SHA-256 8e92f427cfb72072fc605ec6d5f641443c35921b29c39ab2f027776cd533afce. From this directory use a temporary writable copy and supply the frozen 512,665-byte proof at commit 4bad743801321f5359f9486352567862126fe4e4.

```sh
node generate.mjs /absolute/path/to/frozen-submission.lean
python solve.py full /absolute/path/to/cadical
python solve.py selected-allowed /absolute/path/to/cadical
g++ -std=c++17 -O2 -Wall -Wextra -Werror check.cpp -o check
python replay.py selected-allowed full
node boundary.mjs /absolute/path/to/cadical
```

The exact formula, solver, output proof and independent checker hashes are in the JSON receipts. The generator `formula.mjs` is the original authored formula. For each addition the independent verifier assumes the negation of the proposed clause, propagates only bona fide unit literals, and requires an empty active antecedent or a contradictory assignment. It rejects negative RAT hints. The separate orientation-only generator expands the four geometric obstructions directly on the 560 signs.
