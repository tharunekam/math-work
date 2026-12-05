# Local edge-edit bounds for the 52 square-free eight-cubes

For every 682-edge graph $G$ in `q8_multi_stars.txt`, each square-free
683-edge graph has edge-set Hamming distance at least 17 from $G$.
Every square-free 682-edge graph at distance at most 14 from $G$ belongs
to the 52 listed graphs. These finite conclusions allow edits at
arbitrary locations and in all eight directions.

## Original blockers

Given an absent edge $e$, consider the squares whose only absent edge
is $e$. Write $B(e)$ for the collection of their three-element sets of
present edges. Distinct squares through $e$ share no other edge, so the
members of $B(e)$ are pairwise disjoint. After deleting a set $S$ of
original edges, $e$ can be added by itself exactly when $S$ meets every
member of $B(e)$. Call such an absent edge exposed by $S$.

The exact search in `q8_edit_radius.cpp` fixes a budget $k$ on original
edge deletions and a target of $t$ new edges. For gains it uses $t=k+1$.
For size-neutral neighbours it uses $t=k$. A candidate with more than
the target size can be reduced to the desired size by removing newly
added edges.

Order the absent edges by decreasing blocker count and then by edge
index. Guess the first edge $a$ in the proposed set of additions. Edges
before $a$ can be omitted. For each member of $B(a)$ choose an original
edge to delete. If a solution with deletion set $D$ exists, the recursion
has a choice that initializes $S$ inside $D$. At any node it can expose
another candidate by branching over one deleted edge in each of its
still-unmet blockers. The disjointness of these blockers bounds the
number of new deletions required. A node can be discarded if fewer than
$t$ candidates could individually be exposed within the remaining
budget.

Whenever at least $t$ candidates are exposed, enumerate their $t$-sets
that contain $a$. For a proposed set $A$, consider $G-S+A$. If there is
a full square, each feasible extension of $S$ must delete an original
edge in that square. Branch on those edges until the graph is
square-free or the budget is exhausted. Thus the search checks joint
compatibility of the proposed additions. To see completeness, follow
the branches for the actual $a,D,A$. Every still-unexposed member of
$A$ can be exposed by choosing suitable members of $D$. When all its
members are exposed, the full-square branch can also choose from $D$.

The gain search succeeds in ruling out up to six deletions even at
the individual-exposure stage. The neutral search tests the
multi-addition square constraints and compares the resulting labelled
graphs with the input set. The checker validates every input against all
1,792 squares.

| Deletion budget | Gain-search states | Candidate sets for a gain | Neutral-search states | Candidate sets for a neutral move |
|---:|---:|---:|---:|---:|
| 1 | 0 | 0 | 12 | 12 |
| 2 | 0 | 0 | 27 | 0 |
| 3 | 48,519 | 0 | 49,923 | 4 |
| 4 | 733,104 | 0 | 734,655 | 104 |
| 5 | 2,280,665 | 0 | 2,299,325 | 0 |
| 6 | 28,447,525 | 0 | 30,043,917 | 4 |

```sh
g++ -std=c++20 -O3 q8_edit_radius.cpp -o q8_edit_radius.bin
./q8_edit_radius.bin q8_multi_stars.txt 0 6
./q8_edit_radius.bin q8_multi_stars.txt 1 6 0 52 neutral
```

## Restricting growth to shared blockers

There is a second exact test for *individual exposure*. Suppose some
set $D$ of at most $K$ original deletions exposes more than $|D|$ new
edges. Among such witnesses choose one minimizing $|D|$. Choose
$A$ of size $|D|+1$ among the exposed edges and let $a$ be its first
member in the specified order. Initialize $S$ with one element of
$D$ from each blocker of $a$. An edge with no blockers gives an
immediate witness with $S$ empty.

While possible, choose an unexposed $e$ in $A$ that has at least one
blocker meeting $S$. Add one member of $D$ from each still-unmet
blocker of $e$. Every step strictly enlarges $S$, and $S$ stays inside
$D$. If growth stops before producing a surplus, partition $A$ into
the edges exposed by $S$ and the rest. No blocker of a remaining
edge meets $S$, so all those edges are exposed by $D\setminus S$.
If at most $|S|$ edges of $A$ are exposed by $S$, then more than
$|D\setminus S|$ are exposed by $D\setminus S$, contradicting
minimality of $|D|$. Consequently the restricted search must
encounter a surplus whenever one exists. At a node, it need only
try candidates with a blocker already hit by $S$. The independent
implementation in `q8_blocker_growth.cpp` builds its cube from
endpoint pairs and verifies any reported surplus by trying individual
edge additions on the graph after those deletions.

## Restricting growth for jointly feasible gains and new neutral graphs

For a finite family $\mathcal F$ of equally sized square-free graphs,
choose a square-free counterexample requiring the fewest deletions from
any member of $\mathcal F$. A counterexample means a gain in size or an
equally sized labelled graph outside $\mathcal F$. Denote its added and
deleted edges relative to that starting graph by $A,D$. A gain can be
reduced to one extra edge. Use the same anchor as above and initialize
a nonempty set $S\subseteq D$ from its blockers. An edge with no
blockers immediately gives a one-edge gain.

Enlarge the eligible steps to include any not-yet-exposed member of
$A$ that shares any square with any deletion in $S$. Choose one
deletion from $D$ for each still-unmet blocker as before. If none
such remains, write $V$ for the true additions exposed by $S$ and
$W=A\setminus V$. No square containing an edge of $W$ contains any
edge of $S$. In particular, $W$ is jointly feasible after deleting
only $D\setminus S$. Any full square in that graph would contain a
member of $W$ and would have to lose an edge of $S$ in the given
square-free counterexample.

If $S\ne D$ and $|W|\ge |D\setminus S|$, this operation either gives
a smaller gain, a smaller external neutral move, or another member of
$\mathcal F$. In the last case the original counterexample is reachable
from that family member by removing only $S$, again contradicting
minimality. Thus at such a stalled proper subset $S$ one has
$|V|>|S|$. Select $|S|+1$ of the exposed true additions, including the
anchor. If they are jointly feasible, they give a gain immediately.
Otherwise choose a full square they create. Some original edge of that
square belongs to $D\setminus S$, so trying its original sides extends
the search inside $D$. When $S=D$, all true additions are exposed.
Testing exposed sets of size $|S|$ and $|S|+1$ detects the required
external neutral move or gain. All branches strictly increase $S$,
apart from checks of completed assignments.

The optional `joint` mode implements this argument. A run on the whole
family tests its closure. A partial selection of source indices tests
just that selection of anchored searches.

The seven-deletion individual-exposure replay completed 91,746,906
recursive visits across all 52 graphs. The seven-deletion joint replay
completed 112,899,630 visits and found no gain or external neutral
graph. Therefore a square-free 683-edge graph requires at least eight
deletions and nine additions from each source, and an external 682-edge
graph requires at least eight of each. A positive-control replay with
only the first source in the family recovers one of the removed family
members.

```sh
g++ -std=c++20 -O3 q8_blocker_growth.cpp -o q8_blocker_growth.bin
./q8_blocker_growth.bin q8_multi_stars.txt 7
./q8_blocker_growth.bin q8_multi_stars.txt 7 0 52 joint
```
