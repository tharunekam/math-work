# Power-of-two cycles in a nearly cubic graph of order at most 21

The registered hypothesis allows two exceptional vertices of degree at least two. Every other vertex has degree at least three. The graph may be disconnected, and its degrees have no upper bound.

A cycle of length 4, 8, or 16 suffices. No other power of two between 4 and 21 is possible. For an order-by-order search, enlarge the exceptional set to a set of two vertices and relabel them 0 and 1. All vertex relabelings used by the search must preserve this marked pair.

1. Test the proposition using an independent finite graph search. Grow a subgraph until it has all required lower degrees. At an underfull vertex select exactly enough new neighbors to reach its lower bound. Already saturated vertices remain available as new neighbors. Reject an addition that closes a simple path of length 3, 7, or 15.
2. Independently validate any positive graph witness by enumerating its simple cycles and checking every degree. A genuine counterexample would refute the registered statement and must be reported with its exact finite graph.
3. If all branches close, reduce the search using embeddings of previously verified subgraphs, or prove analytic bounds that shorten the search. Prove the finite checker's soundness in Lean and require the original checker to accept the exact upstream statement.
