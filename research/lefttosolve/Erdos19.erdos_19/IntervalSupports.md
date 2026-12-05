# The interval-coloring route is already in the upstream reduction

Upstream commit `0b319a3eeccd7cad1847713dd73934b8cfca56a4` contains
this construction in `reductions/Erdos19.erdos_19.R1.lean`.
`EFLInterval.reflect_support` and `EFLInterval.endpoint_sums_ne` give the
modular step. `EFLInterval.color_shared` and `EFLInterval.color_family`
already color simultaneously intervalizable heavy supports alongside all
legal pairs. `EFLInterval.relabel_two_sets` and `relabel_at_most_two`
also construct the ordering for up to two heavy supports. The surviving
`OMA.R_Erdos19_erdos_19_R1.H1` explicitly excludes intervalization.

Let K be a linear family on n points with all supports of size at least two.
Suppose its supports of size at least three are intervals in a single linear
ordering of the points. There is no degree restriction on the graph of
two-element supports. Assign the labels 0 through n−1 in the given order.
Give an unordered pair {u,v} the color u+v modulo n. Give each larger
interval [a,b] the color a+b modulo n.

* Two different two-element supports sharing u have different sums, by
  cancellation in the cyclic group.
* A pair through u in [a,b] could have color a+b only if its other point
  had label a+b−u modulo n. The ordinary integer a+b−u lies in [a,b],
  so the pair would meet the interval twice. This violates linearity.
* Two distinct large intervals that meet in exactly one point must meet
  at endpoints of both. In the order [a,v], [v,b] their colors are a+v
  and v+b. Equality modulo n would give a=b as labels, although a<v<b.

In particular every matching of large supports can be colored together with
arbitrary legal pairs: concatenate the blocks in any order, then the unused
points. The construction also allows intersecting heavy supports admitting
the consecutive-ones property above. In an EFL configuration it applies to
shared supports; the standard private-vertex extension then colors the graph.
For n=0 or n=1 a support family with all sizes at least two is empty.

The disjoint-block ordering is an application of the upstream theorem. Further
work on the mixed-rank residual must handle families without any such ordering.
