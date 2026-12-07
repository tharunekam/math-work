# Unrestricted fixed-label rims in ZFC

Written supporting theorem for Erdős 595, 2026-12-07. This settles the fixed-edge-label version of the unrestricted spoke obstruction, not the universal arbitrary-rim-colouring condition of the root reduction. No Lean replay of the set-theoretic construction is claimed.

## Exact independent-blow-up theorem

For a simple graph B on a set U, put W = U × ω₁ and let H have adjacency
`(u,α) ~ (v,β) iff u ~_B v`.
Thus H is the independent blow-up of B, with each fibre independent. There exists a *single fixed* symmetric edge labelling c:E(H) → ℕ such that

    H admits d:W → ℕ with no edge xy satisfying d(x)=d(y)=c(xy)
    iff B admits a proper vertex colouring U → ℕ.

In fact the implication from a proper vertex colouring of B holds for *every* edge labelling of H. In the other direction the construction uses Moore's rectangular strong colouring theorem in ZFC, not an additional axiom.

Moore, *A solution to the L space problem*, JAMS 19 (2006), 717–736, Theorem 1.1, constructs f:[ω₁]² → ω₁ such that for all uncountable A,D⊆ω₁ and every ξ<ω₁ there exist α∈A, β∈D with α<β and f({α,β})=ξ. See the author's arXiv abstract and primary paper: https://arxiv.org/abs/math/0501524 and https://pi.math.cornell.edu/~justin/Ftp/Lspace.pdf (Theorem 1.1). The ordered rectangular conclusion, not merely the square conclusion, is essential here. Compose f with any surjection ω₁→ℕ to obtain q:[ω₁]²→ℕ with the same rectangular property for natural colours.

Define c({(u,α),(v,β)}) = q({α,β}) when α≠β and 0 otherwise. This is symmetric and well-defined because adjacency implies u≠v. Values on nonedges may be set to 0 if using a total symmetric function.

Suppose d avoids the forbidden pairs. For every u, select n(u) such that A_u = {α<ω₁ : d(u,α)=n(u)} is uncountable. Such an n exists because ω₁ is not a countable union of countable sets; choosing the least such n is canonical. If u~_B v and n(u)=n(v)=n, the rectangle theorem supplies α∈A_u, β∈A_v with α<β and q({α,β})=n. The two lifted vertices form an actual edge, and both have spoke colour n and rim edge label n. This contradicts avoidance. Hence n is a proper countable vertex colouring of B.

Conversely, a proper vertex colouring b:U→ℕ pulls back to d(u,α)=b(u). Adjacent vertices have different colours, so no symmetric edge labelling can cause the forbidden pair.

A clique in H projects injectively to a clique in B; conversely choosing a fixed ordinal in every fibre embeds B as an induced subgraph. In particular the construction preserves triangle-freeness and all finite clique bounds. The proof works for every induced base subgraph, with the same fixed labelling c, and even when each retained fibre is restricted to an arbitrary uncountable subset of ω₁: the pigeonhole and rectangle steps are unchanged.

## An explicit triangle-free base in ZFC

Take κ=(2^ℵ₀)⁺ and the shift graph B on pairs (a,b) of ordinals a<b<κ. Two vertices are adjacent exactly when they are consecutive directed pairs (a,b),(b,c), in either order, for a<b<c. A triangle would have a vertex (a,b) with least first coordinate; both of its other neighbours must be outgoing successors starting at b (a predecessor would have strictly smaller first coordinate), so they are not adjacent. Thus B is triangle-free.

If g were a proper countable vertex colouring, let S_a={g(a,b):a<b<κ}. For a<b, the colour g(a,b) belongs to S_a and is different from every g(b,c), c>b, by adjacency; thus g(a,b)∉S_b. The sets S_a would give κ distinct subsets of ℕ, contrary to κ>2^ℵ₀. This proves the required uncountable vertex chromatic number without any appeal to an additional graph existence theorem.

Apply the independent-blow-up theorem to this B. Since |W|=κ, the result is a triangle-free graph of size (2^ℵ₀)⁺ with a single fixed labelling c that defeats every unrestricted natural-number assignment to the spokes. This strengthens the previously proved finite-budget/countable-rim separation (PaletteRim.lean, CountableRim.lean) by allowing unbounded spoke assignments.

## Genuine precolouring noncompactness, and the precise limit of the construction

Add one apex z adjacent to every vertex of H, making a cone J. The cone is K4-free because H is triangle-free. Prescribe c on all the rim edges, leaving the spokes uncoloured. Every extension to a full natural-number edge colouring produces a monochromatic triangle zxy: the spoke assignment d(x) is the colour of zx, and the preceding theorem gives the two matching spokes and rim edge.

Nevertheless every finite collection of the prescribed rim edge colours extends to a triangle-avoiding full colouring of J: take a fresh natural number n not among the finitely many prescribed colours, give every spoke colour n, and give all remaining rim edges a different colour. Every triangle has a rim edge with colour different from n. In particular every finite induced restriction of the fully precoloured rim extends. This is a countable-palette precolouring-extension noncompactness phenomenon, on an explicit K4-free host.

The fixed labelling does NOT supply a solution of the same-host unrestricted spoke target, which quantifies over every countable edge colouring of the host and permits choosing a triangle-free rim depending on that colouring. In fact J itself has a two-colour triangle-avoiding edge colouring if the prescribed rim labels are not imposed: give all rim edges colour 0 and all spokes colour 1. Thus the quantifier cannot be exchanged. The new concrete construction identifies a sufficient mechanism for the fixed-label subproblem and a target for a future colour-forcing gadget, not a proof of the root. A successful gadget would need to force the necessary rectangular label behaviour under an arbitrary countable colouring while maintaining K4-freeness. The external Moore theorem is established ZFC literature; its formalization and the Lean translation of this supporting argument have not been attempted in the native coordinator's active run.

No finite-certificate modules or queued verifier jobs were changed.

## Sharp least cardinal

The continuum-successor shift graph above is self-contained, but the least possible size of a fixed-label obstruction is exactly ℵ₁ in ZFC. Use the classical Erdős–Rado existence theorem for triangle-free κ-chromatic graphs of size κ at κ=ℵ₁. The introduction of Komjáth–Shelah, *Forcing constructions for uncountably chromatic graphs*, J. Symbolic Logic 53 (1988), 696–707, explicitly records this unconditional theorem (https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/forcing-constructions-for-uncountably-chromatic-graphs/4262BCFDFD7C66B7DC34E4755CF51A43). Apply the independent-blow-up theorem to such a base; ℵ₁ × ℵ₁ has cardinality ℵ₁. Conversely every countable rim has an injection into ℕ, which is an avoiding assignment regardless of its edge labels. This also makes ℵ₁ sharp for the resulting precoloured cone obstruction. This sharpening invokes the classical graph existence theorem in addition to Moore's theorem; it is a written ZFC result, not a Lean certificate and not the unrestricted arbitrary-colouring root.
