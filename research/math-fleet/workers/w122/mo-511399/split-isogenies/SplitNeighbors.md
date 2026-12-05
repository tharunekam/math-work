# Split 2- and 3-isogeny neighbors of the marked curves

Starting from 3,254 lists of rational generators, there are 3,246 distinct rational isomorphism classes of marked source cubics before moving by isogeny. Taking all split rational degree-two and degree-three quotient curves produces 119 new classes after one step and 14 further classes after two. No additional class appears at the third step. The breadth-first ledger records 267 directed quotient computations, including returns. The source lists are the 381 high-hit curves, 2,765 Pell curves and 108 high-rank external curves. Each high-hit and Pell list includes its verified division points from the previous packets.

On $Y^2=z(z^2+Az+B)$, the quotient by $(0,0)$ has abscissa $w=z+A+B/z$, ordinate $Y(1-B/z^2)$, and cubic $w((w-A)^2-4B)$. The quotient splits precisely when $B$ is a rational square. Translating each one of the three branch roots to zero gives all three tests.

For degree three, use every rational root $t$ of the three-division polynomial. Its polynomial over the rationals has leading coefficient three. A root-free reduction at a good prime $p>3$ certifies that no rational root exists. The code factors over the rationals when that local exclusion fails. Put $w=X-t$, so the cubic is $w^3+uw^2+vw+k$ and the division condition is $v^2=4ku$. The quotient has translated abscissa $z=w+2v/w+4k/w^2$ and ordinate $Y(1-2v/w^2-8k/w^3)$. Its cubic is $z^3+uz^2-9vz-27k-8uv$. All three images of the source roots are rational and distinct. The [Lean file](SplitIsogenies.lean) checks the cleared ordinate identity and the degree-two factorizations, and the generator validates the curve equation for every propagated point. These identities are the cyclic degree-two and degree-three Vélu maps.

Two ordered split monic cubics are isomorphic over the rationals if and only if the increasing root triples differ by a rational translation and a positive rational-square scale. The code tests the equality of the normalized middle-root ratio and the square class of a gap. It keeps the first representative and transfers the rational points to it.

| New class population | Signed radius | Finite abscissae | Candidate pairs in both orientations | Indexed gcd tests | Necessary edges |
| --- | ---: | ---: | ---: | ---: | ---: |
| One neighbor of the high-hit sources | 15 | 9,983 | 12,447,555 | 39,894 | 0 |
| 118 neighbors of Pell sources | 8 | 34,482 | 1,227,852 | 30,320 | 0 |
| 14 further neighbors | 12 | 8,778 | 679,224 | 15,173 | 0 |

The source balls include all rational two-torsion translates, so these pairs cover every choice of rational origin and every pole among the four branch points. None of the 108 high-rank external models contributes a new split neighbor of these degrees. The two-step census is exhaustive in rational split isomorphism classes connected by chains of these degree-two and degree-three isogenies with split vertices. The signed-word enumerations concern the propagated generators at the radii displayed.

For a single source point, directly testing the possible quotient $q$ at a lower branch root gives no marked normalization among 904,233 candidates on the original-source neighbor (radius 12 and $q\le200,000$), 7,069,441 candidates on the Pell neighbors (radius 8 and $q\le20,000$), or 2,299,236 candidates on the further neighbors (radius 12 and $q\le40,000$). In the respective outer pools 2, 313 and 50 coordinates had quotient ceiling above the cutoff.

To reproduce the graph, unpack the original and external saturation certificate ledgers in one working directory. Retain the 13 compressed Pell shards. Put the previous [external-saturation](../external-saturation), [three-saturation](../three-saturation) and [two-saturation](../two-saturation) directories on `PYTHONPATH`. Run `python split_isogenies.py orig`, then the same command with `ray` and `external`. Run `python isogeny_paths.py` for the multistep result. For the rational-word search use the C++20 `general_indexed_ball.cpp` and `single_general.cpp` tools in the external packet with the extra argument `all`; each input is generated from the explicit rational points by `general_inputs.py`.
