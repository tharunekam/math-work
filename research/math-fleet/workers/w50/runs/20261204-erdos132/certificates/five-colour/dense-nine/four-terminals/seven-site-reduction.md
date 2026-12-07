# The nine-site Turán equality case

Suppose the exceptional edges of a coloured complete graph on nine sites form a triangle and three independent edges. Suppose they use two colours. Its remaining thirty edges have three colours of multiplicity ten each. If these colours represent planar distances, every six-site subconfiguration using at most four colours must occur among the 111 retained six-site models. Moreover two distinct centres have at most two sites at any fixed ordered pair of distances.

Delete two vertices to obtain a seven-site core with just one exceptional edge colour. If the smaller exceptional colour class has at most two edges, choose one endpoint of each. Otherwise the two classes both have three edges. Two triangle edges of one colour meet, so this colour class also has a vertex cover of size two.

For the seven inequivalent splits of the six marked edges, the explicit choices in `chosen` have one of two seven-site shapes for the surviving marked colour. The first shape consists of three disjoint edges and one isolated vertex. The second consists of a triangle, one disjoint edge, and two isolated vertices. Delete an isolated vertex from either shape to obtain a four-colour six-site root. Conversely, reconstruct the deleted site using only three ordinary spoke colours. This step exhausts 26,244 assignments for the matching shape and 20,412 assignments for the triangle shape. All six-subset projections and circle intersection tests leave 26 and 19 labelled assignments, respectively. They reduce to 14 and 10 seven-site words up to vertex and ordinary-colour permutations.

For each of the seven choices, enumerate every isomorphism from its chosen seven-site marked graph to its canonical shape. Extend both remaining sites with the prescribed marked spokes, assigning each ordinary spoke each of the three ordinary colours. Filter eight-site extensions first against the six-site orbit inventory and the circle intersection bound. Across all seven choices there are 56 compatible candidates for their last distance. Four meet the three multiplicity requirements. In all four, sites 5, 7, and 8 have the same ordered pair of colours (2,1) to centres 0 and 1.

The script reads only the 111 retained six-site rows from the SHA-256-pinned `models.tsv`. The 7-, 8-, and 9-site catalogue rows are unused. `reduction.json` stores seed relabellings, accepted rooted rows, the seven deletion charts and the four final words. The search transcript is an exact program replay. The independent geometry module in this directory checks the four final words in Lean. A kernel proof of the exhaustive intermediate search still needs a source-to-coverage bridge.

Run from this directory with `node exceptional_seven_route.mjs ../../../models.tsv reduction-replayed.json`.

The SHA-256 of the compact replay transcript is `83870175b5dc995710ad410b9df2c9a951116ee836a35afdf4fe66d25e9727c3`.
