# Every global minimum-energy maximizer in Q5 has zero directional defect

Every square-free 56-edge subgraph of Q5 with degrees three or four
has no empty coordinate face. It also has no face consisting of two
opposite edges. Consequently every global maximum-edge,
minimum-degree-energy graph on Q5 has `D_i=0` in all five directions.

The finite value `ex(Q5,C4)=56` is recorded in Zhou, Ma, Yang, Ren, Yang
and Li, *The Extremal Number ex(Q7,C4) and Further Bounds for C4-Free
Hypercube Subgraphs*, arXiv:2611.27284v2, Table 1, which attributes the
five-dimensional result to Emamy-K., Guan and Rivera-Vega.
https://arxiv.org/html/2611.27284v2

## Minimum energy at 56 edges

For every integer d, `(d-3)(d-4)>=0`. A 56-edge graph on 32 vertices has
degree sum 112, so its energy satisfies

\[
E=\sum_v d(v)^2\ \ge\ 7\cdot112-12\cdot32=400.
\]

Equality holds exactly when every degree belongs to {3,4}.
To attain equality, take two identical copies of the 3-regular,
24-edge square-free Q4 graph in `facet-cloning-identities-and-obstruction.md`.
Join corresponding vertices vertically on one Q4 parity class. This
adds eight edges. A mixed square has at most one vertical edge, so the
result is square-free and all its degrees belong to {3,4}.

Thus choosing minimum energy among global edge maximizers gives exactly
the degree condition of the following argument.

## Excluding an empty face

Suppose an empty face exists. Write the dimension-five cube as
`Q2 x Q3`, with the face `Q2 x {000}`. Call edges in Q2 horizontal
and edges in Q3 outer. At each of the four vertices of the empty face,
all three outer edges must be retained because its horizontal degree
is zero and its total degree is at least three.

Fix a Q2 vertex. Its outer Q3 fiber contains the full three-edge star
at 000. Such a square-free Q3 fiber has at most nine edges. Between
weights zero and one there are three edges. Between weights one and
two there are at most three, since for each pair of bits its two
middle edges cannot both be retained beside the retained bottom star.
Between weights two and three there are at most three. In particular,
a nine-edge fiber retains every top edge into 111.

The four outer fibers therefore contribute at most 36 edges. The
seven nonempty-address horizontal Q2 layers contribute at most three
edges each, for a horizontal upper bound of 21. Achieving 56 edges
leaves exactly two possibilities.

| Outer edges | Horizontal edges | Consequence |
| ---: | ---: | --- |
| 35 | 21 | All seven horizontal layers away from 000 have three edges |
| 36 | 20 | Every outer fiber has nine edges |

In the first case, at least three of the four outer fibers have nine
edges. Their three vertices in the top horizontal layer each have
outer degree three. The total degree bound of four leaves horizontal
degree at most one at each of those vertices. A three-edge subgraph
of Q2 is a path with two degree-two vertices, giving a contradiction.

In the second case every vertex of the top horizontal layer has outer
degree three and thus horizontal degree at most one. This top layer
has at most two edges. The other six layers away from 000 have at most
three each. Reaching 20 forces equality in all seven bounds.

Take any horizontal layer with outer address of weight two. All four
outer edges from it to the top layer are retained, one in each outer
fiber. Any horizontal edge common to these two layers would form a
full mixed square. Their horizontal edge sets must therefore be
disjoint. They have sizes three and two inside the same four-edge Q2,
which is impossible. This excludes the second case and proves that no
empty face exists.

## Directional conclusion

At n=5, e=56, and E=400, the exact degree/face identity gives

\[
2D=E-2ne+2^n n(n-1)/4=400-560+160=0.
\]

As `D=a_0-a_(2o)` and `a_0=0`, it follows that `a_(2o)=0` as well.
Both face types vanish globally, so their counts involving any
specified direction vanish individually.

The 54-edge example in `../geodesics/JOINT_NORMAL_POSITIVE_DIRECTION_Q5.md`
has one empty face and a positive directional term despite its star
and direction optimality. The proof above identifies where the global
edge count changes the conclusion in Q5. The general asymptotic defect
bound and its Lean formalization remain open.
