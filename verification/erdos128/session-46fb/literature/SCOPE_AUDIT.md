# D2 literature scope audit

Session `sess-20261214-0605-46fb`; checked 14 December 2026 UTC.

## Primary sources and conclusion

1. César Bispo, Walner Mendonça and Guilherme Oliveira Mota,
   [Sparse halves above one third, arXiv:2612.17292v1](https://arxiv.org/html/2612.17292v1),
   submitted 10 December 2026. Theorem 1.2 requires minimum degree greater
   than one third for finite Vega blow-ups. Section 6 explicitly asks whether
   this condition can be removed. Propositions 4.4 and 4.5 construct halves
   by border completion or by completing an outside independent side; their
   degree-slack estimates retain the degree hypothesis. This is not an
   arbitrary-weight D2 result.
2. Bispo, Mendonça, Mota and Roberto Freitas Parente,
   [LAWCG 2024 proceedings, printed page 42](https://www.lawcg.mat.br/lawcg24/LAWCG2024-annals.pdf#page=42).
   Their one-page abstract announces a reduction for graphs homomorphic to
   a vertex-deleted Vega graph. It describes a sequence transferring sparse
   halves back from an Andrásfai blow-up. The reduction proof is absent;
   the phrase “some vertex” does not identify the deletion cases separately.
   This is a promising lead, not a verified replacement for the owned proof.
3. César Augusto dos Santos Bispo,
   [Metades esparsas em grafos livres de triângulos](https://teses.usp.br/teses/disponiveis/45/45134/tde-21082025-115625/en.html),
   USP master's dissertation, defended 30 October 2024, DOI
   [10.11606/D.45.2024.tde-21082025-115625](https://doi.org/10.11606/D.45.2024.tde-21082025-115625).
   The indexed primary abstract reports two partial results for certain Vega
   homomorphism classes. Its full text could not be retrieved, so the exact
   Chapter 3 hypotheses and transfer argument remain unaudited.

The arXiv claim has an explicit hypothesis gap. The older deletion claim
could be relevant, but no inspected full proof currently closes D2. This
audit makes no novelty claim and does not mark D2 solved elsewhere.

## Reproducible gap witness

`check_min_degree_gap.py` independently reconstructs the source graph in
the paper's index-three notation and checks it against the existing graph
diagnostic. It then exhaustively checks all 16384 vertex subsets using exact
integer/Fraction arithmetic. `minimum-degree-gap.json` records the result.
No fetched script is imported or executed.

In the original D2 labels, give every vertex in `{0,...,12,14}` weight `1/14`.
Then total mass is one, maximum independent mass is `5/14 <= 2/5`, and the
heavy core `{0,...,7}` has mass `4/7 > 1/2`. Vertex 14 has neighbours
`{8,10,12}`, of mass `3/14 < 1/3`. Therefore the D2 premises do not imply
the new paper's minimum-degree premise, even with all 14 donor weights positive.

This is only a scope-gap witness, not a counterexample to the desired sparse
half. For this weighting, `{0,1,2,9,10,12,14}` already forms a half with three
undirected edges and ordered energy `3/98 <= 1/25`.

The exact label map is:

| Paper labels | Original labels |
| --- | --- |
| r0, r1, r2 | 0, 1, 2 |
| b0, b1, b2 | 3, 4, 5 |
| g0, g1 | 6, 7 |
| x_r, y_r | 8, 11 |
| x_b, y_b | 12, 9 |
| x_g, y_g | 10, 13 |
| x, y | 14, 15 |

D2 is the induced graph obtained by deleting `y_g` and `y`. Consequently it
embeds in either corresponding one-vertex deletion. If the announced
unrestricted deletion theorem and its proof are recovered, the inclusion is
the relevant finite map; weighted transfer still needs formal justification.

## A small conditional construction worth preserving

The following is our direct weighted calculation, inspired by whole-border
completion. It does not discard any hypothesis from a published theorem.

Let disjoint sets `T,Q` satisfy: `T` is independent; no edge joins `T` to `Q`;
`a = w(T) <= 1/2`; `q = w(Q) > 0`; and `m = 1/2-a <= q`. Define a new weight
by retaining `w` on `T`, multiplying it by `m/q` on `Q`, and setting it to
zero elsewhere. It is nonnegative, dominated by `w`, and has mass exactly
one half. Its ordered energy is `(m/q)^2 E_Q(w)`. Thus the explicit polynomial
condition `m^2 E_Q(w) <= q^2/25` suffices. This condition can be proved by
direct algebra in a suitable region; no generic certificate tree is needed
for that region.

For D2, useful choices have a very small induced graph on `Q`:

| T | Q | Induced path in Q |
| --- | --- | --- |
| `{0,1,2}` | `{9,10,12,14}` | `9—10—14—12` |
| `{3,4,5}` | `{8,10,11,14}` | `8—14—10—11` |
| `{6,7}` | `{8,9,11,12,14}` | `9—8—14—12—11` |

Each row satisfies the required independence and no-cross-edge facts by
the exact source graph. The capacity and energy inequalities still need
proof. Heavy-core mass greater than one half alone does not give all those
inequalities, and no claim is made that these three rows cover the entire
D2 domain. This is a possible small-region proof or search heuristic.

## Retrieval limits and next source to inspect

The primary arXiv HTML and PDF, and the primary LAWCG PDF, were readable.
USP's landing page is indexed, but its full-text URL and DOI returned errors
in the web reader. The named local-browser fallback was also unavailable:
the Browser connector reported that the originating browser context was
required. No alternative browser or secondary summary was used to assert
the thesis's mathematical content.

The attempted full-text filename, reported by the primary landing page, is
`Dissertacao_CesarAugustoDosSantosBispo_.pdf`, conventionally under
`https://teses.usp.br/teses/disponiveis/45/45134/tde-21082025-115625/publico/`.
Chapter 3's deletion cases and sparse-half transfer lemma are the precise
remaining literature targets. No shared Git operations were performed.
