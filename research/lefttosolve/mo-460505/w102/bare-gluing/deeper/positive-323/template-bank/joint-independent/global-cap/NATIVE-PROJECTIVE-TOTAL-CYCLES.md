# Projective totals have period three after one step

Consider the regular ternary translation family on 2,187 points. For a nonshort projective direction d, set f(d) to the projective representative of its nonzero signed line total D(d). This forgets only the sign of the total. The functional graph of f consists of 109 disjoint connected components. Each contains a directed three-cycle with two further points mapping directly to each of the three cycle vertices.

## The local projective triangle

Each vector host has 13 projective directions. Its four short points form a quadrangle Q. Its nine nonshort axes form three signed long orbits of three consumed directions each. Each orbit has a four-point projective line as support, with its three consumed directions and one hole, the unsigned value of its total. All four points on each such line are nonshort. These are the local host facts used in the construction census and in DIAGONAL-TOTAL-GRAM.md.

A projective change of coordinates puts Q in the form [a], [b], [c], [a+b+c] for an independent triple a,b,c. Its three diagonal points are [a+b], [a+c], [b+c]. Their determinant is −2, nonzero over F₃. The sides connecting pairs of these diagonal points are the three exterior lines to Q. Each side contains its two diagonal endpoints and two additional nonshort points. Each of the six additional points lies on just one exterior side.

The three signed long orbits must occupy those three distinct exterior lines. Two hypothetical three-arm orbits on the same four-point line would share at least two consumed directions and hence their signed total and orbit. A private point on an exterior side must be consumed on that side, since both other exterior lines miss it. Therefore each hole is a diagonal endpoint. Each diagonal is consumed on exactly one of the two sides through it and is the hole on the other. Orient a side from its consumed diagonal to its hole. Each of the three vertices has indegree one and outdegree one, yielding one directed three-cycle. The two private points on a side map to its hole too.

## The global function

Every nonshort direction has a unique vector host and the signed total of every long line belongs to that same host. Therefore the nine nonshort directions of a host stay together under f, and the nine-point sets of different hosts are disjoint. There are 109 hosts, 327 diagonal directions and 654 private directions. The period-three points are precisely the diagonals; every diagonal has one periodic and two nonperiodic preimages. In particular f(f(f(f(x))))=f(x) for each nonshort x, and f and f squared fix no nonshort point.

The three periodic points of each component span its vector host as a linear three-space. A proposed chain d → h → u fixes that host as span(d,h,u): d and h span the exterior side containing its two private axes and two diagonal endpoints, while u is the third diagonal point off that side. The successor of u is the other diagonal on the first side. Thus a complete signed function determines the vector hosts and their local orientations, and a partial function can already contradict the directed cycles. A candidate pair of signed rows is rejected by this rule only when its forced assignments violate one of these identities.

The coordinate audit checked all 234 projective quadrangles, 468 cyclic orientations and 3,744 signed models. It inspected all 33,696 nonshort directed arrows and every preimage count. The accompanying Lean module formalizes the endpoint orientation, local map identities, preimage cardinalities, and the globally indexed fourth-iterate identity. The explicit link to the original design uses the geometric hypotheses above.
