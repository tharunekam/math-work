# Stationary two-state digit transducers for the nine partition rows

Choose a binary transducer independently for each row. The machine has two states, starts at state 0 and reads the canonical binary representation of each positive multiplicity \(m\). Allow either direction independently in each row. There are arbitrary next-state maps on the four pairs (state, input bit). On traversing an edge multiply the sign by an arbitrary edge sign, and at the end multiply by the terminal sign of the final state. For the largest family, both terminal signs are unrestricted and row entry zero is prescribed separately as \(+1\). Thus all rules that satisfy the original constant convention using an empty word or an explicit zero digit are included.

**Proposition.** No product of nine rows from this family is flat through unshifted degree 26. There are such products through degree 25. Among all the degree-26 nine-row word prefixes flat through degree 25, the failing coefficient is \(3\) in 52 cases, \(5\) in 127, \(7\) in 8 and \(9\) in 10. The obstruction appears in degree 35 of the original shifted product.

These counts are for distinct finite sign-word tuples rather than labelled representations of identical words. There are 197 surviving degree-25 tuples in the largest family. No new choice is available at 26 for any of those tuples. The following nested versions illustrate the role of the terminal convention.

| Transition signs | Terminal signs on positive inputs | Last flat degree | Distinct surviving tuples there | First impossible degree |
| --- | --- | ---: | ---: | ---: |
| All \(+1\) (ordinary DFA with output) | Initial-state terminal fixed at \(+1\) | 22 | 8 | 23 |
| Arbitrary | Initial-state terminal fixed at \(+1\) | 24 | 43 | 25 |
| All \(+1\) | Both terminal signs arbitrary | 22 | 46 | 23 |
| Arbitrary | Both terminal signs arbitrary | 25 | 197 | 26 |

**Proof by finite enumeration.** The largest per-row family has \(2\cdot 16\cdot16\cdot4=2048\) raw choices for direction, transition map, edge signs and terminal signs. The initial state can always be renamed 0. At horizon \(N\) generate the row word for multiplicities \(0,\ldots,\lfloor N/k\rfloor\) under every one of these choices and retain each distinct word. This includes every constrained infinite row because higher multiplicities do not enter the truncated product.

At degree \(d\), only rows with \(k\mid d\) expose a new entry, at \(m=d/k\). A target coefficient receives this entry times the constant terms of all the other rows. The remaining contributions involve entries determined in earlier degrees. Try every allowed combination of the new entries, retain all those with coefficient in \(\{-1,0,1\}\), and continue. This induction visits every viable tuple of row prefixes. Its counts at successive degrees are recorded in the receipt.

The code independently reproduces the result by two methods. One enumerates signed transitions as integers in \(\{-2,-1,1,2\}\), encodes finite row words as integers, partitions each row's surviving language by its next bit and computes coefficients from the multiplicity tuples of individual integer partitions. The other enumerates separate transition and output masks, builds a separate prefix trie in each row, and updates the coefficients of partial products by ordinary convolution. The full per-degree counts and every terminal histogram agree. Each receipt includes a finite witness through the previous degree. Bit \(m-1\) of its row word is 1 when the sign at positive multiplicity \(m\) is negative. At these horizons all occurring integer counts of partitions are at most 1,549, so all signed coefficient arithmetic is exact.

A two-state signed transducer can produce nonperiodic rows and can retain information other than the last input bit. Here its rules are stationary. The separate adjacent-digit certificate allows its visible-bit interaction signs to change at every level. These obstructions do not cover arbitrary row signings in the original MO151173 problem.
