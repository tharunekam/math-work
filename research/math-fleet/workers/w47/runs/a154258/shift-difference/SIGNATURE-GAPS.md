# First missing distance for each ordered pair of Fibonacci parities

Record a shift's signature as the parity of its linear term and of the Fibonacci value that gets squared. The admissible signatures are (odd, odd), (odd, even), and (even, odd).

For each source and target, consider only positive distances with the parity required by those signatures. The table gives the first distance absent between such shifts, placing the smaller shift in the row and the larger shift in the column.

| Lower shift | Odd, odd | Odd, even | Even, odd |
| --- | ---: | ---: | ---: |
| Odd, odd | 48 | 17 | 35 |
| Odd, even | 27 | 14 | 14 |
| Even, odd | 33 | 12 | 4 |

Each entry lies strictly below 55 and differs from every Fibonacci number. The proof in PARITY-GAPS.md applies simultaneously with \(K=13,H=48\) and preserves both signatures. For each entry, the shifts of the two prescribed types in that finite rectangle occupy residue sets \(A,B\) with \((A+d)\cap B=\varnothing\). The complete sets are archived. All 95 smaller compatible distances, counted across the nine independent pairs, occur with indices at most 10. The attached checker recomputes every residue and every explicit ordered witness with exact integers.

The lower right entry also has a direct congruence proof for infinitely many distances. Every even Fibonacci value is 0 or 2 modulo 8, as the Fibonacci pair returns to (0,1) modulo 8 after 12 steps. Every odd square is 1 modulo 8. Thus a shift of type (even, odd) is 1 or 3 modulo 8. Two such shifts cannot differ by 4 modulo 8. Distance 2 occurs.
