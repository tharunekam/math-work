# Eight-point signotopes from the existing nine-point theorem

The target is `Erdos107.erdos_107.R2.H2.R1.H2.R1.H1`. For an ordered triple $a<b<c$, let $o(a,b,c)$ be a Boolean sign. On $a<b<c<d$, the four faces, in order, are

$$
(x,y,z,w)=(o(a,b,c),o(a,b,d),o(a,c,d),o(b,c,d)).
$$

The target allows precisely the four-bit words with at most one change of sign. It forbids a four-set all of whose triple signs are false, and forbids a five-set all of whose triple signs are true. It asks for a five-set on which every fixed middle point has a single sign throughout its incident triples with that middle. The reduction registering this precise statement was contributed by `mattdorman`, PR 219346. [Registered source](https://github.com/lefttosolve2/open-math-agents/blob/e5e86a4490fc580d77b7dcbed9534d783dcf2c55/reductions/Erdos107.erdos_107.R2.H2.R1.H2.R1.lean).

## Elementary consequence of the previously certified case

The canonical nine-point theorem `Erdos107.erdos_107.R1.H1.R1.H1` assumes the same packet condition and guarantees a five-set whose every quadruple satisfies $x=y$ and $z=w$. Its existing certified proof uses a reverse-unit-propagation certificate. The nine-point result and its SAT proof predate this extension. The exact proof blob used for the comparison is `e3a3ef508d6265a6cf07e957423a160dada53cae`. [Earlier proof](https://github.com/lefttosolve2/open-math-agents/blob/8a86813c1c0dfab375b6763e7bc251de77394d58/proofs/Erdos107.erdos_107.R1.H1.R1.H1.lean).

Adjoin one new greatest point $p$ and give every increasing triple ending at $p$ the sign false. The old packets are still legal. Every new packet has the form $(x,0,0,0)$, so its last three faces have the same sign and it is legal. Apply the existing theorem to the resulting nine points.

If its five-set contained $p$, then for every increasing triple $a<b<c$ among the other four points the equality of the first two faces of $(a,b,c,p)$ would give $o(a,b,c)=o(a,b,p)=0$. These four old points would form a forbidden cap. Consequently the entire five-set consists of old points.

For a fixed middle point $j$ of this set, the second face equality on each $a<b<j<k$ equates the signs with left endpoints $a,b$. The first face equality on each $a<j<k<l$ equates the signs with right endpoints $k,l$. Any two choices of endpoints can be connected by first changing the left endpoint and then the right endpoint. Thus every such triple with middle $j$ has the same sign. For the smallest and largest points the condition is vacuous. This proves the registered conclusion using only the prohibition on false four-caps.

The converse of the last logical step also holds on arbitrary ordered sets. If the signs are constant at each fixed middle point, both the first two and the last two faces of every quadruple agree. In particular the quadruple and chord formulations of a convex five-set are equivalent even without an orientation axiom.

## Independent finite audit

`signotope_audit.py` enumerates signs directly in increasing order of the greatest point. After each single Boolean assignment it checks every quartet whose final face has appeared for a second sign change or a false four-cap. On every newly complete five-set, it tests the middle-point formulation directly. A rejected constraint uses only already assigned bits, so later choices cannot repair it. The exhaustive search uses no SAT clauses or certificate hints.

| Number of ordered points | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|
| Legal orientations with neither a false four-cap nor a chord pentagon | 2 | 7 | 35 | 170 | 457 | 0 |

The complete eight-point run tests 801,970 single-bit choices. An unrestricted control enumerates 2, 8, 62, and 908 legal signotopes on three through six points. An independent comparison over all $2^{10}$ possible five-point sign tables checks both formulations of the conclusion; exactly eight satisfy them. The count eight also follows because each of the three internal middle points freely chooses its one sign.

The direct SAT proof of the eight-point target is a separate implementation. The extension is a short independent derivation from the existing nine-point theorem. The finite case carries no independent monetary reward and does not settle the full sharp convex-polygon conjecture.

## Sharpness on planar point sets

Put the seven points at integer abscissae from 0 to 6 and respective ordinates $0,-4,-3,-1,-4,-1,0$. Give an increasing triple the sign true when its signed determinant is positive. The smallest absolute value of the 35 determinants is one, so the points are in general position. Of the 35 four-packets, eight have no sign change and 27 have one. Each four-packet has a positive face. Each of the 21 five-sets contains a middle point with both triple signs. Independently computing their convex hulls gives three triangles and eighteen quadrilaterals. Consequently eight is the exact threshold in the registered cap-free problem, even for point sets in the real plane. The complete integer checks are in `sharp_seven.py` and `sharp-seven.json`.
