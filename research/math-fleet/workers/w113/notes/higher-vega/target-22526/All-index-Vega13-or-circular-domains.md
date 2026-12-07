# Which higher Vega supports map to the original Vega13 or an Andrásfai graph?

For every index $i\ge2$, a physical induced support in the original $3i+7$-site Vega graph maps homomorphically into the original weighted Vega13 or some Andrásfai graph **if and only if it avoids eight induced subgraphs**. The following table identifies the obstructions by their core word and exterior mask. A, B and C are the three original core phases, in the order of their coordinates along the elementary word $(ABC)^{i-1}AB$. The six low exterior bits name the cyclic ring. The next two name the apices. The last column records the first index and an actual support mask containing the model as the entire induced graph.

| Word | Exterior | Sites | Edges | Number of minimal presentations | First index and mask |
|---|---:|---:|---:|---:|---|
| ABCABC | 63 | 12 | 25 | 3 | 3, 16347 |
| ACBACBACB | 63 | 15 | 36 | 3 | 6, 8346261 |
| ABCABCAB | 85 | 12 | 23 | 6 | 3, 22015 |
| ACBACBACBACBA | 85 | 17 | 42 | 6 | 9, 5726623061 |
| BCABCAB | 87 | 12 | 24 | 6 | 3, 22526 |
| CBACBACBACBA | 87 | 17 | 43 | 6 | 8, 987081301 |
| BCABCA | 95 | 12 | 24 | 6 | 3, 24542 |
| BCABCA | 219 | 12 | 22 | 3 | 3, 56286 |

The result transfers the normalized unordered sparse-half inequality to every arbitrary real weighting on any accepted support. Its equality cases are exactly balanced complete blow-ups of a five-cycle on the physical occupied vertices, by the two original target theorems. Each forbidden graph excludes homomorphisms to these two types of targets. Its sparse-half inequality may independently follow from another theorem. In particular, the double-apex deletion result applies directly to every support occupying neither outer apex. It adds 8, 232, 3912 and 50473 supports beyond the displayed characterization at indices 3, 4, 5 and 6. [Vega13 all-weightings and equality](https://github.com/tharunekam/math-work/blob/c4ab6fac075b0885dd570397eb5a604dc8658514/research/math-fleet/workers/w113/release/all-weightings/Vega13-equality.md) · [Original circular support and weighted transfer](https://github.com/tharunekam/math-work/commit/5e807ced8f8f60328f7a0ed422bec3f557dade6d) · [Bispo, dissertation](https://teses.usp.br/teses/disponiveis/45/45134/tde-21082025-115625/pt-br.html)

## Proof from the original physical adjacencies

There are 221 exterior masks for which the entire core maps to an Andrásfai graph. Every core subsequence then maps to the same target. For the other 35 masks, each partial support that maps to an Andrásfai graph also maps to $A_3$ by the earlier word certificate. The eight residues of $A_3$ map to the original Vega13 vertices $(0,1,10,2,3,5,4,9)$ in order. The checker verifies every physical edge of this map. Thus for each of these 35 masks it suffices to decide whether the physical support itself maps to Vega13. [Complete original exterior certificate](https://github.com/tharunekam/math-work/commit/8f4fa79582e2c815105ad1c3044ebdde913090df) · [Partial-word bounds and their maps](https://github.com/tharunekam/math-work/commit/5e807ced8f8f60328f7a0ed422bec3f557dade6d)

Enumerate every edge-preserving assignment of occupied ring vertices to the thirteen physical vertices and require the prescribed adjacent images for the occupied apices, including the edge when both apices occur. For a fixed assignment, keep the triple of allowed image sets $(P_A,P_B,P_C)$ for future core vertices. Initially these are the intersections of the appropriate ring-image neighbourhoods. When a letter of phase $c$ is added, choose its image $x\in P_c$. The only new restriction on later core vertices is that each later letter of phase $c+1$ maps to $N(x)$. Thus intersect $P_{c+1}$ with $N(x)$, with indices modulo three. This is exactly the core edge rule. It checks every required edge once. A larger triple in componentwise inclusion admits every continuation of a smaller one, so the state retains precisely the maximal triples from all available assignments. The empty state is failure. Induction gives the exact homomorphism decision for every word, of any length.

Every transition preserves or strictly reduces the union of the componentwise principal ideals under the current antichain. The strict transitions consequently form a finite acyclic graph. At a state, the minimal forbidden words are obtained from the non-self transitions by prefixing their letter to each minimal forbidden suffix, then deleting subsequence-redundant words. The empty state's sole minimal forbidden word is the empty one. Indeed a self-transition as first letter could be dropped from a minimal forbidden word. Removing any other letter still describes an induced subgraph with the same exterior. To obtain minimal **physical** obstructions, also test the eight possible one-vertex exterior deletions. The resulting 925 reachable states give 39 minimal word/exterior presentations, which full adjacency-preserving and adjacency-reflecting permutations identify with exactly the eight graphs in the table. Conversely the presence of any of these as an induced subgraph excludes the larger support by restriction of a homomorphism.

## Exact number of covered physical supports

Write $U_i$ for the total count, including the empty support. For the physical graph of order 16 it is 65,420 of 65,536, independently checked against the original 16-site explicit maps. For indices 4, 5, 6 and 7 the counts are 520,472, 4,121,848, 32,511,700 and 255,787,548. The limiting fraction is $221/256$.

An exact formula for all indices is

$$U_i=\frac{221}{2}8^i+4^i\sum_{j=0}^5 c_j\binom{i}{j}+2^i\sum_{j=0}^{10} e_j\binom{i}{j}+8,$$

where
$$c=(27/2,31/2,20,229/16,41/4,51/16),$$
$$e=(-4,12,0,-2,-3,1/2,19/16,11/32,-13/16,-21/32,-3/16).$$

To verify the count, each physical coordinate may be omitted or included. If $M_c$ is the deterministic transition on a letter $c$, the multiplicity operator for that site is $I+M_c$. Compose the three such operators in word order for $T$, the action of one complete core column. Apply the two final A/B operators to the vector that is one on every accepting state and zero on failure. The verifier multiplies this vector by $(T-8)(T-4)^6(T-2)^{11}(T-1)$ and checks all 925 resulting coordinates are zero. The 221 universal exteriors contribute $221\cdot2^{3i-1}$. Thus the displayed sequence and the actual count obey the same linear recurrence of order 19. They coincide on 45 initial indices by integer counting of the actual automata. The limiting fraction follows by dividing by $2^{3i+7}$.

The original generator is `physical_word_maps_to_vega13.py`. Its table is `vega13-and-circular-word-automata.json`. Run `python verify_vega13_union_counts.py --regenerate` in this worker directory to regenerate all automata, verify their minimal obstructions, reclassify all 39 literal induced adjacencies, check the independent order-16 census and prove the recurrence. The complete output is in `vega13-and-circular-union-replay.json`. The original Vega16/Vega13 graph input SHA256 is `4ab15c28b16aca4b5c4ae9c2e2a483360522abaea0a9114ec0dbd32df187df52`.


## The eight minimal obstructions at independence two fifths

Although these eight induced graphs miss the two original target domains, each of the eight separately satisfies the same sparse-half inequality with physical balanced-five-cycle equality whenever its maximum independent mass is at least $2/5$. This includes the 15-vertex model first appearing at index 6 and both 17-vertex models first appearing at indices 8 and 9. On any proper support, the minimal obstruction characterization supplies an ordinary target map. For the full occupied support, masses greater than $2/5$ are strict by the independent-set inequality and a site of weight at least $1/5$ is covered by the heavy-twin theorem. For the remaining case of equality at independence $2/5$, apply the same linear necessary conditions as in `Original-Vega16-at-two-fifths.md` to the literal graph of each word/exterior. All signed cells fail even before the optional tied-neighbourhood branch. The companion file `verify_higher_minimal_critical.py` independently reconstructs the eight graphs from the word definitions, lists every positive-support maximal owner, and checks the nonnegative integer Farkas combinations in `critical-higher-minimal.json.xz.b64`. Its readback is `higher-minimal-critical-replay.json`. The uncompressed dual packet has SHA256 `ba689329e25f5474c6007010c64a72e27bed2992ed2a9877c6e67032788f35de`.
