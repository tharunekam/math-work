# Low rows and monotone arc changes at maximum signed score

Let a directed simple graph have no opposite arcs. A fork is a triple with two arcs from one common source. Designated holes have no fork. Ordinary triples are all remaining triples, and the ordinary family is K4-free. Write F=E-H.

## Three low rows inside a hole

Assume a designated hole lies on three vertices whose outgoing degrees are at most one. Delete every outgoing arc from these three vertices. They sourced no forks, so all ordinary triples and holes remain as before. Then add a two-edge star on the designated hole.

Every internal opposite arc was removed in the first step. The star creates exactly one new fork, on the designated hole. Remove that hole from the designated collection. The ordinary family is unchanged and H falls by one, so F increases by one.

Thus at maximum F, the set L of vertices with outgoing degree at most one contains no designated hole. Any four vertices in L have no fork and hence must contain a hole by K4-freeness. It follows that |L| is at most three.

At F13=161, the full low-source-set distribution therefore has373 possible sets in a five-hole instance. These are all subsets of size at most three except the five designated holes. The original427-set relaxation also included49 four-sets and the five hole triples.

The same conclusion applies to any twelve-point restriction attaining F12=124. Its low-degree set is computed using its restricted outgoing rows.

## A single low row

Let u lie on hole uvw and have outgoing degree at most one. If neither v nor w sends to u, delete the outgoing row of u and replace it with arcs to v and w. The same argument preserves the ordinary family and raises F by one. Therefore maximum F forces

    1[d_u<=1] <= 1[v->u]+1[w->u]

for every incidence of a vertex with a designated hole.

## Adding one blank arc

Suppose uv is blank and the outgoing row of u is S, of size k. Put

    t = number of holes {u,v,w} with w in S.

Adding u->v creates exactly k new forks. A newly affected triple cannot already have a fork at v because v->u is absent. It cannot already have a fork at w because u->w is present. Exactly t affected triples were holes and the other k-t were ordinary.

Remove those t holes. The ordinary family only shrinks, so K4-freeness is preserved. The changes are

    Delta F = -k+2t,
    Delta H = -t.

At F13=161,H5, the global bound5F-H<=800 is attained. Hence a blank pair must satisfy11t<=5k. For a fixed outgoing-row event with11t>5k and v outside the row, the arc v->u is forced. Averaging gives a linear row-marginal inequality.

At F12=124,H3, the bound4F-H<=493 is attained. The corresponding blank-pair condition is9t<=4k. A restriction below the tilted bound has the explicit slack added to the right.

## Maximum-arc qualification for empty rows

If a row is empty, adding an arc across a blank pair changes no fork, ordinary triple, or hole. It increases the arc count by one. Thus a representative of maximum arc count within a nonempty fixed F,H family has every other vertex sending to each empty-row vertex.

This final conclusion uses the choice of a maximum-arc representative. The preceding maximum-F and attained-tilted-score conclusions hold for every template satisfying their stated score hypotheses.

## Independent finite controls

The checker exhausts all729 four-vertex orientations and every legal designated-hole assignment. It directly rebuilds ordinary masks after each modification, checks asymmetry and hole validity, and verifies the exact score changes. Retaining a newly forked hole is rejected as a negative control. These tests verify the modification code and arithmetic. The generic arguments above provide the size-independent proof.

    node verify.js

The retained receipt was obtained by a successful V8 execution of the exact function body. Lean formalization of the generic changes remains a separate deliverable.
