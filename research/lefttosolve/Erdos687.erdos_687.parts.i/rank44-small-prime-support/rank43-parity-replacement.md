# At least fourteen odd classes must move to reverse parity across a rank-43 maximal interior

Normalize a rank-43 gap of width 610 with coprime endpoints at 0 and 610. Consider any rank-44 system covering the same 609 interior integers with its parity class reversed. At least 14 of the original 42 odd prime residue classes must be changed. This bound uses the cost of losing the original class whenever its prime is assigned a different residue.

In the original interval the odd positions are $2h+1$ for $0\le h\le304$. Let $U$ be the 77 half-indices unhit by any of the original odd rows. A prospective repair changing at most $d$ of those rows supplies at most $b=d+1$ new prime classes; they must already cover $U$. In a partial assignment $P$ of new classes, discard each original class whose prime occurs in $P$, and provisionally retain every other original class. Every half-index missed by the resulting collection must receive one of the remaining $b-|P|$ new classes. For an unused odd prime $q$, compute the maximum occupancy $m_q$ of a residue on this actual residual set. The total number of additional hits cannot exceed $b-|P|$ plus the sum of the $b-|P|$ largest values of $\max(0,m_q-1)$. Primes above 304 can contribute only a singleton. This estimate allows later choices to retain any old class they would actually need to discard, so a failed bound is decisive.

Enumerate classes meeting $U$ at least twice, considering primes in a fixed order and choosing at most one class per prime. A class with at most one currently uncovered point of $U$ can be deferred. Its possible contribution elsewhere in the original interior is fully allowed by the residual bound, which always includes all prime labels outside $P$, even labels passed earlier in the ordering. If the remaining number of points in $U$ is at most the remaining budget, evaluate the residual capacity and, if needed, exact set cover on the whole residual. For budgets 12, 13 and 14 every leaf already fails the capacity or preceding $U$-stock bound. The two maximal rank-43 orientations are mirror images, so the result applies to both. Since changing $d=13$ rows supplies only 14 new rows, reversal requires at least 14 old odd-row changes.

| Available new rows | Search nodes | Prunes from the actual 305 sites | Unresolved leaves |
|---:|---:|---:|---:|
| 12 | 876 | 516 | 0 |
| 13 | 10,751 | 6,816 | 0 |
| 14 | 205,823 | 124,862 | 0 |

The [replayer](rank43-parity-replacement.mjs) reads the [independently verified old phase](rank43-four-row-edits.json). This is a lower bound for the actual row-replacement problem. The exact twelve-label result concerns only the 77 initially unhit sites with all 42 original odd rows temporarily retained.
