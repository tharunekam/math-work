# Positive integer certificates for the nine-vertex reduction

The data certifies that every four-clique-free core on nine vertices extends to a proper four-colouring after adding any independent family of vertices whose total graph has at most 28 edges. The already published exhaustive pairing proof establishes the same finite statement. These certificates give a smaller explanation for each core by listing proper colourings and integer inequalities.

Fix a core with edge budget $b=28-e$. An attachment is a triangle-free neighbourhood $S$ in the core, with cost $d(S)=|S|$. It blocks a proper colouring when all four colours occur on $S$. Every effective attachment costs at least four. Removing ineffective attachments preserves every potential obstruction, so it suffices to consider exactly $m$ attachments for each $0\le m\le\lfloor b/4\rfloor$. Any individual attachment in such a family has cost at most $b-4(m-1)$.

A node carries the remaining count, remaining budget and the neighbourhoods selected earlier. Its proposed colourings are proper and extend to every earlier neighbourhood. The independent checker considers all 512 neighbourhood masks when checking each node.

## A surviving colouring

A node can give one proper colouring. It verifies that this colouring misses a colour on every earlier neighbourhood and on every admissible remaining neighbourhood of cost at most $b-4(m-1)$. Every allowable family of the remaining size extends using this colouring.

## Integer weights

A node can give proper colourings $c_i$ with positive integer weights $w_i$, a nonnegative integer $\alpha$ and a signed integer $\beta$. For every allowable remaining neighbourhood it verifies
\[
 \sum_{i:\,S\text{ blocks }c_i}w_i\le\alpha d(S)+\beta.
\]
It also verifies
\[
 \sum_i w_i>\alpha b+\beta m.
\]
If $m$ attachments jointly blocked every listed colouring, summing their inequalities would give a contradiction. The sign of $\beta$ is unrestricted because the attachment count is exact. Duplicate appearances of a neighbourhood cause no problem.

The verified Lean statement `W868.CoverSearch.counted_weights` expresses this argument with typed palette and attachment indices. A pure-core formulation is being checked independently for the pinned toolchain.

## Branching

When a single inequality does not close a node, choose a compatible proper colouring $c$. A family blocking all compatible colourings must include an allowable neighbourhood $S$ blocking $c$. There is one child for every such $S$. The child decreases the count by one and the budget by $d(S)$, while its proposed colourings must additionally extend to $S$.

The independent checker confirms that the list of children is exactly the complete list of allowable neighbourhoods blocking $c$, without duplicates. A finite induction over the tree proves the node. The pure-core Lean theorem `W868.CoverSearch.counted_pivot` gives this inference rule.

## Verification format

The generator can use numerical linear programming to seek small integer weights. Every claimed certificate is checked with exact integer arithmetic, explicit adjacency tests and explicit proper colourings. The verification program uses Python's standard library.

A record identifies the core by a 36-bit edge mask in increasing maximum-endpoint order. Its `colours` array has one root for each possible count, starting at zero. Colourings are encoded by two bits per vertex. Leaf tag `C` supplies one colouring. Leaf tag `W` supplies $\alpha$, $\beta$ and the weighted palette. Node tag `P` supplies the chosen colouring and an exact list of neighbourhood-child pairs.

The complete graph coverage comes from the explicit permutation tables in `cover-nine-packet.tar.gz`. The positive certificate replaces the numerical obstruction search after that coverage is established.

## Complete certificate statistics

The independent standalone replay checks all 14,664 representatives with exact integer arithmetic and exits successfully.

| Certificate item | Count |
| --- | ---: |
| Cores requiring no pivot | 14,559 |
| Cores requiring one pivot level | 105 |
| Single-colouring leaves | 14,763 |
| Weighted leaves | 34,075 |
| Pivot nodes | 106 |
| Weighted palette entries | 182,901 |
| Proper colourings inspected, summed over cores | 128,352 |

Every tree has depth at most one below its root. The largest weighted palette has 39 entries. The complete numerical data occupies 538,105 bytes when compressed with gzip. The eight general list-based inference statements have passed strict Lean 4.37.0-rc2 checking, with only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Reproduction

After extracting the positive-certificate packet, the following command checks the full set of 14,664 representatives. It uses only Python's standard library. The optional worker count divides independent records among processes.

```sh
python3 nine_positive_verify.py cores-9.json nine-positive-certificates.jsonl.gz --workers 3
```

To regenerate certificates, install NumPy and SciPy and run the search against the same representative list. The separate checker establishes the resulting exact integer claims.

```sh
python3 nine_positive_generate.py cores-9.json regenerated-certificates.jsonl
python3 nine_positive_verify.py cores-9.json regenerated-certificates.jsonl --workers 3
```

The finite calculations use the graph-coverage tables in the preceding archive, whose SHA-256 is `8319c44f28727df5e405f5613eb4fa186fb29465e30905dd95bfb09008d58e26`. The independent numerical verifier checks the supplied palettes and all possible remaining neighbourhoods. A complete Lean kernel replay of the numerical data remains to be built.
