# Exact odd faces are incompatible with the minimum-energy tie-breaker in Q6

## Statement and scope

Among square-free spanning subgraphs of `Q6` with exactly 132 edges, the
minimum value of `sum_v degree(v)^2` is 1096. Every odd-face graph with
the same edge count has energy 1104. Consequently **no minimum-energy
132-edge graph is odd-face**.

This is a finite obstruction to imposing exact oddness together with the
minimum-energy tie-breaker. It does not obstruct the weaker goal
`D=o(2^n n^2)`: the exhibited energy minimizer has `D=-4`. Nor does it
obstruct choosing an odd-face graph if the energy tie-breaker is dropped;
132-edge odd-face examples are known.

The argument below independently checks the witness and proves the
fixed-edge-count energy minimum. It does not supply a new proof of the
unrestricted upper bound `ex(Q6,C4)<=132`. Using that published equality,
the same example is a minimum-energy global edge extremizer. No Lean
certification or novelty is asserted here.

## Verified witness and provenance

The local file `reference-q6-132.jsonl` is an exact copy of Minamo
Minamoto's released nonodd witness:

https://github.com/minamominamoto/c4free-hypercube/blob/b94577fd5e06e62e1c6895b7e4d2b0abeaea411b/q6_edges_132.jsonl

The source commit is `b94577fd5e06e62e1c6895b7e4d2b0abeaea411b` and its
Git blob is `6159c0c634a14a48a814b2696b9307e199b6957b`.
`reference-q6-132-provenance.json` records the immutable source routing.

Our independent checker verifies all 132 edges are distinct cube edges,
and checks every unordered pair of the 64 vertices has at most one
common retained neighbor. Therefore the graph is square-free. It also
enumerates all 240 faces and directly obtains the degree histogram

\[
\#\{v:d(v)=4\}=56,\qquad \#\{v:d(v)=5\}=8.
\]

Hence its degree sum is 264 and its energy is

\[
56\cdot4^2+8\cdot5^2=1096.
\tag{1}
\]

## This is the absolute minimum at that edge count

For every integer `d`,

\[
(d-4)(d-5)\ge0,
\qquad d^2\ge9d-20.
\]

Any graph on 64 vertices with 132 edges has total degree 264. Summing
the inequality yields

\[
\sum_vd(v)^2\ge9\cdot264-20\cdot64=1096.
\tag{2}
\]

Equality holds exactly when all degrees belong to `{4,5}`. The verified
witness attains (2), so it minimizes energy among all graphs at that
edge count, and in particular among square-free cube subgraphs.

## Oddness forces strictly larger energy

Suppose an odd-face graph on `Q6` has 132 edges. Let `a1,a3` count its
one-edge and three-edge faces. Every edge belongs to five faces, so

\[
a_1+a_3=240,\qquad a_1+3a_3=5\cdot132=660.
\]

Thus `a3=210`. Every pair of distinct retained edges sharing a vertex
lies in one unique cube face. A three-edge face contributes two such
pairs, and a one-edge face contributes none. Consequently

\[
\sum_v\binom{d(v)}2=2a_3=420.
\]

It follows that

\[
\sum_vd(v)^2
 =2\sum_v\binom{d(v)}2+\sum_vd(v)
 =840+264=1104>1096.
\tag{3}
\]

This proves the asserted incompatibility without assuming anything
about how the odd-face graph is constructed.

The general square-defect identity gives the same comparison:
`energy=2*n*e-2*faces+2D`. Thus every energy minimizer at these parameters
has `D=(1096-1104)/2=-4`, while an odd-face graph has `D=0`.

## Relation to published finite optima

Minamoto, arXiv:2603.29127v5, Theorem 1, proves odd-face maxima
`g(6)=132`, `g(7)=304`, and `g(8)=682`, with released witnesses. Its
Sections 1 and 8.5 identify the degree sequence of the nonodd Q6 file;
we recompute that sequence above. Primary paper:

https://arxiv.org/html/2603.29127v5

That paper explicitly distinguishes the unrestricted Q6 upper bound,
which it imports from H. Harborth and H. Nienborg, *Maximum number of
edges in a six-cube without four-cycles*, Bull. ICA 12 (1994), 55--60.
The latter proof has not been independently reconstructed in this note.
Our fixed-132-edge conclusion is independent of that imported upper bound.

## Verification

The exact command is

```text
python w33-research/overlap/verify_q6_energy_odd_obstruction.py
```

The JSON receipt records exit status zero, the copied file's SHA-256
and Git blob hash, the degree and face counts, the energy minimum, and
the gap of eight to every odd-face graph at the same edge count. The
checker is standard-library Python and contains no call to a search or
optimization solver. It does not certify the asymptotic root theorem.
