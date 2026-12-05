# Field coverage of a potential-modularity argument

The WP continuation clause ranges over every number field. Theorem 9.3.4 of Boxer, Calegari, Gee and Pilloni gives potential modularity and the meromorphic continuation in their Conjecture 2.8.6 for an elliptic curve over a quadratic extension of a totally real field. The allowed quadratic extension can have mixed signature. Allen, Calegari, Caraiani, Gee, Helm, Le Hung, Newton, Scholze, Taylor and Thorne independently establish potential modularity for elliptic curves over CM fields. [Boxer–Calegari–Gee–Pilloni, Theorem 9.3.4](https://www.math.uchicago.edu/~fcale/papers/surfaces.pdf) · [Allen and coauthors, Annals of Mathematics](https://annals.math.princeton.edu/2023/197-3/p02)

## A mixed-signature cubic test

Take $K=\mathbb Q(\sqrt[3]{2})$. The polynomial $X^3-2$ is irreducible over $\mathbb Q$ by Eisenstein's criterion at $2$. Its three embeddings into $\mathbb C$ send the generator to the three cube roots of $2$, of which two are nonreal.

Suppose a finite tower $L/F/\mathbb Q$ had $F$ totally real, $[L:F]\leq 2$, and an embedding of $K$ into $L$. The image of the generator would be a root of $X^3-2$ of degree at most two over $F$. Hence this cubic would be reducible over $F$. Every reducible cubic over a field has a linear factor. A root in $F$ would embed the cubic number field into $F$. Each complex embedding of that subfield extends to a complex embedding of $F$, because $F$ is a finite separable extension and $\mathbb C$ is algebraically closed. Extending a nonreal embedding contradicts total reality.

Thus even allowing larger totally real base fields does not put this cubic in the family covered by Theorem 9.3.4. The same argument applies to every cubic number field with a nonreal embedding. The obstruction concerns this proposed field-inclusion step. The continuation and BSD assertions for curves over the cubic field remain separate mathematical questions.

## Consequence for the proof

Any use of this literature for the universal WP statement needs a further argument for fields beyond the indicated family, as well as a comparison with the exact uncompleted Lean L-series. Within the totally real quadratic-extension family, the paper supplies a mathematical continuation result. Its formal transfer would still need the normalized local factors and archimedean factors. The rank equality, global Sha finiteness and leading-coefficient formula are additional clauses.

This is a paper proof of the obstruction to this route. The Lean worker separately checks the cocycle, regulator and L-series lemmas recorded in the research directories.
