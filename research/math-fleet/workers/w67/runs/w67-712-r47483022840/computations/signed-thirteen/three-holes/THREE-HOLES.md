# Three holes cannot attain signed score 161 on thirteen vertices

Let E count ordinary triples, H count nonfork holes, and F=E−H. For a
vertex i let h_i count its holes, r_i its signed degree, and q_ij its
signed pair codegree. Thus q_ij is its ordinary pair codegree minus its
hole pair codegree. In particular q_ij is at least minus the number of
holes containing both endpoints.

Use the established bounds F≤124 and E−2H≤122 on twelve vertices. At
F=161 on thirteen vertices every r_i has the form 37+s_i with s_i≥0,
and the s_i sum to two. Consequently there is either one exceptional
vertex with s=2, or two exceptional vertices with s=1. A regular vertex
has s=0.

Suppose H=3. The twelve-vertex E−2H bound gives

\[
124-s_i-(3-h_i)\le122,
\qquad h_i\le1+s_i.
\]

On eleven vertices, the ordinary caps at zero, one, two, and three holes
are respectively 92, 94, 95, and 96. Their signed caps are 92, 93, 93,
and 93. The two-vertex deletion identity therefore gives

\[
q_{ij}\le6+s_i+s_j.
\]

The inequality is stronger by one when the deleted pair meets all three
holes. For a regular i, its twelve displayed caps sum to
12·6+2=74. Its twelve actual pair codegrees also sum to 2r_i=74.
Every cap is therefore attained, and a pair containing a regular vertex
cannot meet all three holes.

An exceptional vertex cannot lie on two or three holes. If it lies on
three, pair it with any regular vertex. If it lies on two, the remaining
hole contains a regular vertex. Each choice contradicts the preceding
pair condition. Hence every vertex lies on at most one hole, and the
three holes are disjoint.

If there is one exceptional vertex, each of its twelve pair codegrees
equals eight. Their sum would be 96, whereas twice its signed degree is
78. This is impossible.

Otherwise let a,b be the two exceptional vertices. Each has pair
codegree seven to each of the eleven regular vertices. Its total pair
codegree is 76, so q_ab=−1. The holes are disjoint and ordinary pair
codegrees are nonnegative. Therefore a,b lie in the same hole and their
ordinary pair codegree is zero.

Choose one regular vertex from each of the other two holes and delete
these two vertices together with a. Every hole is removed. If x is the
signed value of the deleted triple, the ten-vertex signed score is

\[
161-(38+37+37)+(7+7+6)-x=69-x\ge68.
\]

The established hole-free ten-vertex upper bound is 67. This contradiction
excludes H=3 at F=161. Equivalently, after the previously established
H≥3 reduction, an order-thirteen score-161 candidate has H≥4.

## Independent arithmetic replay

Run `python three-holes.py`. The script enumerates all 36 labeled
incidence cases. Regular vertices lie on at most one hole. The single
exceptional vertex may have any of the eight incidence masks. With two
exceptional vertices, their masks have size at most two, giving 28
unordered pairs of the seven allowed masks. The remaining regular
incidences are fixed by the requirement that each hole contain three
vertices.

The integer replay rejects 22 cases by a regular cap sum, four by the
single exceptional sum, seven by the exceptional pair's lower bound,
and three by a ten-vertex deletion cap. Increasing every ten-vertex cap
by one gives three surviving incidence cases as a nonzero control.

`SignedThirteenThreeHoles.lean` checks the cap-saturation lemma and the
arithmetic implications used above. It imports `Init.Omega` and
`Init.Data.List.Basic`. The combinatorial interpretations of the
incidence counts and deletion identities are given in this note.

```sh
LEAN_MIN_IMPORTS=Init.Omega,Init.Data.List.Basic \
  python w67-dec6/pinned-lean/lean.py -j1 -DElab.async=false \
  check-cuts/residual/signed161/SignedThirteenThreeHoles.lean
```

The five printed axiom audits use the standard axioms `propext`,
`Classical.choice`, and `Quot.sound` as recorded in the checker stdout.
