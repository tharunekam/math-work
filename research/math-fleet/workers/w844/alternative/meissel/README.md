# Bounded-table Meissel certificate for the two large endpoints

The upstream proof in PR 125387 contains a generic Legendre fold, a cube-root Meissel identity, and a verified 30030-period sieve. Its verified rank table goes through 4,774,224. Its shortcut equivalence assumes the table covers every integer below the squared cube-root cutoff. Applying that assumption literally to the second endpoint would require a table through 967,894,320.

Apply the shortcut only when the queried argument lies inside a certified table. Outside that range evaluate the exact Legendre subtraction. This retains the original fold on all inputs and permits a table bounded near the square root. The two existing accepted H1 proofs already give the sums of all quotient ranks, so the semiprime contribution needs no second verification of those sums. Their companion accepted proofs supply the triangular sums of the predecessor ranks and the prime counts at both interval endpoints.

| Input | Cube-root cutoff | Sum of quotient ranks | Sum of predecessor ranks | Semiprime count | Required rough count |
|---:|---:|---:|---:|---:|---:|
| 11092009835083 | 22301 | 272207163267 | 28541728892 | 243665434375 | 626147927074 |
| 30110134441897 | 31110 | 714256494025 | 72184320776 | 642072173249 | 1645742691408 |

The last column is the remaining exact count of positive integers through the input with no prime factor at most the cutoff. The numerical profiler takes its prime ranks from an independent sieve, uses a 30030 wheel, and uses a small exact dynamic table for short recurrence rows. The profile can be recomputed in disjoint ranges of prime ranks. The first 35 top-level terms for the smaller input took 512547 recurrence visits. Its independent small-case controls compared 80 results with direct enumeration. The remaining target values in this table are arithmetic predictions until an independent computation or Lean proof verifies them.

The mathematical identities originate with Legendre and Meissel. The upstream Lean certificate credits Physbuzz, Daniel Veljjanoski, rleshner, VestigeClub, and Genbox. Use the exact upstream proof blob `9b8cfcbb02906c12a8b0a857bf51089d6a14823b` to reproduce that source. The bounded-shortcut proof and evaluation below are part of W844's existing claim. The active special-leaf development and its enrolled publication groups continue independently.
