# A finite transfer proof of Shar’s sextic permutation-count formula

Let $a_n$ count the permutations of length $2n+3$ containing an occurrence of $21\oplus\cdots\oplus21$ with $n$ summands. Then for every $n\ge 2$,
$$
3a_n=32n^6+96n^5+80n^4+16n^3+38n^2+59n+39.
$$
The proof uses integer arithmetic on a finite directed graph. The complete generator and calculation are in [transfer.py](transfer.py). The argument does not require an assumed onset of polynomiality, or any values from the OEIS table. [Original conjecture](https://oeis.org/A271648) · [Shar's thesis, chapter 4](https://sites.math.rutgers.edu/~zeilberg/Theses/NathanielSharThesis.pdf)

## Encoding a permutation

Represent a permutation by a perfect matching from its ordered rows to its ordered columns. At step $t$ reveal row $t$ and column $t$, indexing from one. Before this step, list the unmatched earlier rows in order, and likewise the unmatched earlier columns. Both lists have the same size $d$.

There is one event that matches the new row and column to each other. Every other event is a pair $(i,j)$ with $i,j\in\{-1,0,\ldots,d-1\}$. If $i\ge0$, match the new column to earlier row number $i$ (zero-based in the old list). If $j\ge0$, match the new row to earlier column number $j$. An index $-1$ leaves the corresponding new endpoint unmatched. Remove the consumed earlier endpoints and append any unmatched new endpoints to their own lists.

Starting with empty lists, a word of these events that finishes with empty lists makes a perfect matching: each edge is specified when its later endpoint is revealed, and no endpoint is reused. Conversely a perfect matching dictates exactly one such word, since the partner of each new endpoint is either the other new endpoint, an identifiable earlier endpoint, or a future endpoint. This bijection uses the uncolored permutation only.

## Recognizing an occurrence

Mark three rows and three columns as surplus. A valid marking matches surplus rows to surplus columns. Among the remaining rows and columns, a row of retained rank $k$ must match the column of retained rank $f(k)$, where $f(k)=k+1$ for $k$ odd and $f(k)=k-1$ for $k$ even. Thus an odd-length permutation with a valid marking contains the required pattern, and an occurrence gives such a marking by declaring its complement surplus.

The unmatched lists stay short along every valid marking. At the cut after $t$ rows and columns, let $u,v$ be the numbers of surplus rows and columns seen. There are $t-u$ retained rows and $t-v$ retained columns in the exposed prefix. For $K=t-u$, every $f(k)$ with $k\le K$ is at most $K+1$, and at most one lies above $K$. When $K\ge t-v$, at most $K-(t-v)+1$ lie above $t-v$; when $K<t-v$, none do. At most $u$ exposed surplus rows can have future partners. Thus $d\le\max(u,v)+1\le4$. The same count holds for the column list by equality of the two sizes.

For a fixed coloring of a prefix after time $t$, store $u,v$, and two ordered lists. For a surplus unmatched endpoint store a symbol W. For a retained unmatched endpoint of rank $k$ store $f(k)-t$, the opposite rank still required, shifted by the current time. An unmatched retained row can survive only if its required column rank exceeds $t-v$. An unmatched retained column has the analogous lower bound $t-u$. If these bounds fail before the edge was formed, its required endpoint has already been exposed and cannot be matched at a later step. For a surviving numerical entry, its value lies between $-2$ and $1$, since $u,v\le3$ and every retained rank exposed by time $t$ is at most $t$. The current time parity suffices.

A transition guesses independently whether the newly revealed row and column are surplus, discarding any choice exceeding the budget of three. Lower each old numerical entry by one to change its time origin. If the new row is retained and $u$ surplus rows preceded it, its rank at step $t$ is $t-u$, with relative value $-u$. Its required column rank has relative value $-u+1$ when $t-u$ is odd, and $-u-1$ otherwise. The column uses the same rule with $v$. A surplus endpoint uses W for both fields.

For a new edge to an earlier endpoint require its stored demand to equal the newly arriving endpoint's relative rank or W. For an edge between the two new endpoints test the row's demand against the column's rank: this also tests the converse because $f$ is an involution. Update the lists according to the event, keeping the demands of new unmatched endpoints. Discard any result with $d>4$, or with a rank demand already passed as described above.

Each surviving colored transition makes exactly the prescribed rank and type checks on the new edges. Conversely a valid marking survives every such check and both discard rules. At the end, accept a coloring if the lists are empty, $u=v=3$, and length is odd. Every endpoint has then been paired compatibly, so these conditions are sufficient as well as necessary.

## Counting each host once

Begin with time parity zero, no surplus endpoints and empty lists. A deterministic state stores the parity and the set of all surviving colored states for the same uncolored prefix. For each event take the union of all its colored successors; an empty union rejects the event. The list size is common to all members of a deterministic state because only the uncolored events determine that size. By induction on word length, the set after any word consists precisely of the surviving colorings summarized above. A state accepts when at least one of them accepts. Therefore uncolored permutation words with two or more different occurrences contribute exactly once.

Enumerate these deterministic states from the start in breadth-first order. Store a matrix $T$ whose entry $T_{ij}$ is the number of different events carrying state $i$ to state $j$. Let $e$ be the zero-one column of accepting states. Then $(T^k e)_i$ counts the length-$k$ accepted continuations from $i$, by induction on $k$. In particular $a_n=(v_n)_0$, where $v_n=T^{2n+3}e$ and state zero is the initial state.

## The finite integer computation

The complete graph has 370 reachable states, 1,669 nonzero matrix entries and two accepting states. The graph digest from the supplied generator is `bd35ba5fe147765121b1cb75a9f40bf7595c9123a10cb81f39934718c9c148d8`. The computation starts with $e$, applies $T$ three times for $v_0$, and repeatedly applies $T^2$ through $v_9$. The initial coordinates are

| $n$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $(v_n)_0$ | 6 | 119 | 2,279 | 18,042 | 83,921 | 284,428 | 782,795 | 1,859,374 | 3,957,717 | 7,738,336 |

For $d_n=\sum_{j=0}^7(-1)^{7-j}\binom7jv_{n+j}$ the numbers of nonzero coordinates at $n=0,1,2$ are 17, 4 and **zero**. This is a test of every one of the 370 coordinates. Its input is the transition rules and the surplus count three. It can be reproduced with `python transfer.py`.

Since $v_{n+1}=T^2v_n$, linearity gives $d_{n+1}=T^2d_n$. It follows that $d_n=0$ at every $n\ge2$. The initial coordinates consequently obey a monic seventh-order recurrence from index two. The stated numerator is a degree-six polynomial, so its seventh forward difference also vanishes. Direct substitution gives its values equal to $3(v_n)_0$ at $n=2,3,\ldots,8$. These seven initial equalities and the common recurrence prove the formula for all $n\ge2$.

## Independent checks

A second implementation stores the retained endpoint’s own rank relative to the current retained count on its own side. Matching uses the difference between the two sides’ retained counts to reconstruct the required rank. It generates its graph in a different traversal order and independently finds 370 reachable states and 1,669 weighted arcs. Its degree-zero through degree-six forward differences at the initial state, starting at $n=2$, are 2,279, 15,763, 50,116, 84,512, 78,720, 38,400 and 7,680. It checks that every entry of the next difference vector is zero. [Independent verifier](independent_check.py) · [Output](independent_check.log)

A direct enumerator also checks all permutations through length nine against the subsequence definition and gives 6, 119, 2,279 and 18,042 for $n=0,1,2,3$. [Direct enumerator](independent/brute_counts.cpp) · [Output](independent/brute-counts.log)
