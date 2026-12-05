# Coloring mixed families by labeling heavy supports as intervals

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

The proof uses only a common ordering of the heavy supports. Extending it
to arbitrary intersecting heavy supports needs a different labeling argument.
This note records a proof on paper; its Lean implementation and its relation
to the existing reduction tree are tracked separately.
