# Local hole-collision strengthening of the single-pole core theorem

This is a substantive strengthening of wrong_gap_pole.md, not a replay.
It removes the residual E budget entirely at the boundary t=k-1,
including with positive bounded holes. The previous short order band
was correct but weaker. Use the same hypotheses, notation and finite
threshold (T) from that note. W18 and W103 attribution preserved.

## 1. Local common-neighbor injection

After the single-pole extraction, the core T has t vertices of
degree g, ordinary vertices have degree k, and u=t+1-k>=0.
All core vertices have private cells P_i. Each ordinary hole has no
core neighbor, and ordinary multi rows M' have at least two core
neighbors. The pole, if any, has no ordinary neighbor. Retain
a'_i=|N(i) intersect T| for core vertices and a_v for ordinary rows.
Write h=|H| and r'=|M'|. For each private row x in cell P_i,
    a'_i + sum_{z in M' intersect N(x)}(a_z-1)
       <= u + |N(x) intersect H|.                          (1)
This is the two-walk ledger into T, and uses no degree assumption on
the removed pole.

For ANY subset X of the original neighbors of a vertex v not in H,
if every member of X has a hole neighbor, then |X|<=h. Indeed, each
hole and v have at most one common neighbor, so the sets
X intersect N(z), z in H, cover X and each have size <=1.
This elementary injection strengthens the earlier global weighted
ledger by retaining individual common-neighbor capacities.

Apply this to a core vertex i and X=P_i. If a'_i>u, (1) forces
every member of P_i to meet a hole, hence n_i<=h. Likewise if an
ordinary multi row v has a_v-1>u, every private neighbor of v
must meet a hole, so p_v<=h. We obtain the exact implications
    n_i>h => a'_i<=u,
    p_v>h => a_v<=u+1.                                    (2)
These implications hold even outside the large-parameter regime.

Under (T), all private cells and all ordinary multi private-neighbor
sets have size >h. To see this, every i has a private row, hence
a'_i<=u+h by (1). The core degree g>=s-C, the pole contributes
at most 1 incidence, and at most r' ordinary multi rows neighbor i.
Thus n_i>=g-u-h-r'-1>=s-3*C-2>h (u<=C+1, h+r'<=C).
Every ordinary multi row was nonheavy before the extraction and
has a_v<=s+1-k+h+1<=2*C+2. Consequently
p_v>=k-a_v-(h+r'-1)>=s-4*C-1>h.
Thus the stronger uniform caps hold:
    maximum internal core degree <= u,
    every ordinary multi marked degree <= u+1.             (3)
No extra condition involving D0 from the previous proof is needed.

## 2. Exact bounded-hole boundary and full pole

At u=0, (3) forces the core to be independent and M' empty. In the
earlier order identity E=2e(T)+sum_M'(a-1) is therefore exactly zero.
An exterior pole remains impossible when t=k-1.

If there is an internal pole, its degree p>=s-C>h. For a core vertex
i not adjacent to the pole, its private cell has size g. Every core
vertex j adjacent to the pole has a private cell of size g-1.
There is at most one neighbor per private cell for each private
vertex (otherwise a pair consisting of that vertex and the cell's
core vertex would have two common neighbors). In particular the
intercell graph between P_i and P_j is a matching of size <=g-1.
Each of the p smaller cells therefore costs at least one missing
slot in the g-row cell P_i. But every private row has exactly t
ordinary neighbors (its degree is t+1 and it has one core neighbor).
With no ordinary multi rows, its number of missing private cell slots
among all t cells equals its number of hole neighbors. Summing over
P_i, this total is <=h because each hole meets P_i at most once.
This contradicts p>h. Hence the pole meets every core vertex: p=t.

The exact boundary orders, including for bounded positive h, are
    no pole:       N=t*(g+1)+h,
    internal pole: N=t*g+1+h.                              (4)
In particular the whole interval of residual E and pole-degree
possibilities from the preceding note collapses. In the internal
pole case the core degree g>=t+2 as before; the degree of the pole
is t, and ordinary degree t+1. If h=0, the equal-size private cells
have perfect internal matchings, giving g even in the no-pole case
and g odd in the pole case.

Each hole has at most one neighbor per cell and all its neighbors
are ordinary. Since k=t+1, its degree within H is at least 1. Thus
h=1 is impossible. The number of omitted hole-to-cell incidences is
    sum_{z in H}(deg_H(z)-1)=2*e(H)-h.
For fixed h, all but O(h^2) cells meet every hole exactly once.
The degree-sum parity gives h even when t is even (with or without
pole). When t is odd it gives g even without pole and g odd with
pole. These parity conclusions are weaker than full h=0 matching
parity when t is even, but useful with positive holes.

The graph constructions from wrong_gap_pole.md already give actual
exact controls at h=0 and h=2 with and without pole. In particular
the three-degree graphs at N=4031 and 4033, core size t=62,
ordinary degree 63, core degree 65, full internal pole degree 62,
satisfy (4) sharply. These are not claimed to exhaust all degrees
or orders of arbitrary C4-free graphs.

## 3. Exact audit and formal status

Executable supplementary audit source and result SHA256:
e1b78bc6983db3ec39296a3804d77cf5a4898241f00081a39b0b49c579adc266
09c5fcfb57e57cb6c8a3595a14195b6f1dd45b390b2718ceda57fdca7dc87c47
respectively. Two runs reproduce bytes. 221 genuine C4-free graphs
(including Petersen and triangle expansion of K4), 9092 uniform
outside markings, 32725 private-row ledgers, 7889 large-cell caps,
4116 large-multi caps, 130 positive core collisions and 24 positive
multi collisions; five full core profiles, four boundary profiles
with two positive-hole exact order controls. This supplements, not
replaces, the original wrong-gap audit.

Four Lean auxiliaries in regular/HoleCollision.lean: local covering
injection and its large-cell exclusion, finite sum matching deficit,
exact pole order arithmetic. Require actual compiler receipt. Full
graph-level extraction is mathematical. For t>=k the caps (3) are
new but the unrestricted internal core structure remains open.
No universal forbidden orders or Ramsey root proof.
