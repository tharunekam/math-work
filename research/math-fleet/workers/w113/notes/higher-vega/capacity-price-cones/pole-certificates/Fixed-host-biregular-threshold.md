# An exact high-density threshold for every fixed weighted host

Fix a finite simple graph F, positive site masses w_i of total one, and a selection quota 0<q<1. Set

    P = {x : 0≤x_i≤w_i, Σx_i=q},       Q(x) = Σ_{ij∈E(F)} x_i x_j,
    b = min_{x∈P} Q(x).

Replace each site by an independent fibre of mass w_i, and each allowed host edge ij by a bipartite kernel biregular at relative density p. This means a vertex in i has degree p w_j into j, and conversely. The actual fine edges can differ arbitrarily between blocks. Finite weighted graphs and graphons both qualify. Denote the original unordered minimum on a physical q-selection by β_q.

**Theorem.** For this fixed F,w,q there is a p₀<1 such that every such realization has exactly β_q=p b for all p₀≤p≤1. For every p the worst possible β_q across all graphons is an explicit compact optimization involving only |V(F)| real variables and four elementary rectangle expressions per allowed pair. The set of positive p for which every realization has the exact value p b is an upper interval. With rational input, its endpoint is effectively real algebraic. The host may have arbitrary degrees and may contain triangles.

## Exact rectangular optimization

For proportions a,b'∈[0,1], define

    L_p(a,b') = max{0, a(b'−1+p), b'(a−1+p), p(a+b'−1)}.

The least possible selected edge mass in a single relative-measure-one block with selector proportions a,b' is L_p(a,b'). The four lower bounds follow from the row and column sums and the complement rectangle. Conversely prescribe its selected–selected entry e=L_p(a,b'). The other three entries are pa−e, pb'−e, and p(1−a−b')+e. Each lies in the interval from zero to the product capacity of its rectangle. Indeed the lower end of the feasible interval for e is the displayed maximum, and e=pab' is a feasible point of this interval. Taking constant densities in the four rectangles yields pointwise row and column sums p; empty rectangles can be omitted.

For a fixed mass vector x, split each fibre once into its selected and unselected parts of masses x_i,w_i−x_i. The independent block choices attaining all the rectangle bounds fit together simultaneously. Consequently

    B_F(p) := inf_{realizations} β_q
            = min_{x∈P} Σ_{ij∈E(F)} w_i w_j L_p(x_i/w_i,x_j/w_j).

The minimum is attained by a graphon with at most two parts per original site. For p>0 each L_p/p is nondecreasing in p: divide the four terms by p to obtain 0, a−a(1−b')/p, b'−b'(1−a)/p, and a+b'−1. Therefore B_F(p)/p is nondecreasing. It never exceeds b; in fact β_q≤p b for every realization. A minimizing endpoint of P has at most one partial site, by concavity under two-coordinate mass transfers. Select every full fibre and a constant fraction of the partial fibre to realize exactly pQ(x)=pb. For b=0 this already gives equality at every density.

## Structure at any minimizing quotient

Fix a minimizer z of Q, allowing fractional coordinates. Write H={i:z_i=w_i}, L={i:z_i=0}, I={i:0<z_i<w_i}, and D_i=Σ_{j∼i}z_j. There is λ such that D_i≤λ on H, D_i≥λ on L, and D_i=λ on I. This follows by transferring mass in each feasible direction, or by the first-order condition for a minimum on P.

Whenever i can lose mass and j can gain it, moving s from i to j changes Q by

    s(D_j−D_i) − s²·1_{ij∈E(F)}.

Thus I is independent. Every outside vertex with a neighbor in I is strict (D_i<λ on H or D_i>λ on L). Also no edge goes from a neutral full site to a neutral empty site, where neutral means D_i=λ. This last conclusion uses the exchange above even when I is empty. Let T be the strict outside sites. If T is nonempty, write κ=min_{i∈T}|D_i−λ|>0.

## A local inequality for arbitrary fine structure

Suppose x∈P has ‖x−z‖∞≤r. Write l_i=w_i−x_i on H and g_j=x_j on L. For each edge compare its actual selected mass to the first-order expression

    p[z_i z_j + z_i(x_j−z_j) + z_j(x_i−z_i)].

* On H–H the complement rectangle is nonnegative, so the actual mass is at least p(w_iw_j−w_jl_i−w_il_j). On L–L it is nonnegative. Both are the required first-order terms.
* On H–L it is at least p w_i g_j−l_i g_j: a fully selected first fibre would supply p w_i g_j, and its omitted part can meet the selected part of j in at most their product. At least one endpoint is strict, and hence the error l_i g_j is at most r times a strict endpoint's deviation.
* On H–I it is at least p w_i x_j−l_i x_j. Its shortfall from the displayed first-order term is at most l_i[(1−p)z_j+|x_j−z_j|]≤l_i(1−p+r).
* On L–I it is at least g_i[x_j−(1−p)w_j]. The missing degree into the partially occupied fibre is at most (1−p)w_j per unit in i. The potential shortfall is at most g_i[(1−p)(w_j−z_j)+|x_j−z_j|]≤g_i(1−p+r). The outside endpoint is strict in both cases involving I. There are no I–I edges.

Let Δ be the maximum degree of the unweighted host. Summing over edges, the total possible error is at most Δ(1−p+r)Σ_{i∈T}|x_i−z_i|. The first-order terms sum to p b+pΣ_i(D_i−λ)(x_i−z_i). The latter increment is at least pκΣ_{i∈T}|x_i−z_i|. Choose r>0 small and p sufficiently close to one that pκ≥Δ(1−p+r). Then every selector of these masses has energy ≥p b. When T is empty all relevant edge errors are zero already and κ need not be defined. This proves the conclusion throughout a neighborhood of each individual minimizing quotient, uniformly over all realizations at that density.

## Passing from local to global

The minimizer set of Q on P is compact. Finitely many of the above neighborhoods cover it, with one sufficiently small common bound on 1−p. On the compact complement of a union of smaller open neighborhoods, Q exceeds b by a fixed positive amount (unless the complement is empty). The rectangle lower functional converges uniformly to Q as p↑1: missing edge weight on any allowed block is at most (1−p)w_iw_j. After increasing the common threshold if necessary this complement also has energy ≥pb. Together with the physical endpoint upper witness, this proves the theorem.

The exact rectangle optimization also specifies the smallest possible critical density. For fixed rational w,q, the assertion that all x∈P have rectangle lower bound ≥p b is a first-order formula over the reals with rational coefficients (the endpoint minimum b is rational and the maxima are finite). Quantifier elimination gives a semialgebraic set of densities with computable algebraic endpoints. Continuity of the minimum and monotonicity of B_F(p)/p on p>0 show that the positive equality region is a closed upper interval, relative to (0,1]. The local argument proves that this interval has positive length. Its computability does not require an a priori uniform modulus across varying w.

In particular this gives an exact high-density law for every fixed weighted Vega or Petersen template once its original physical minimum is known. On balanced odd cycles, `Odd-cycle-biregular-spectrum.md` determines the actual critical density n/[2(n−1)] and the whole spectrum below it.

The accompanying `verify-fixed-host-biregular.py` checks the rectangle transport and monotonicity with integer fractions, the full endpoint enumeration against all graph types on four labeled sites on several finite capacity grids, and the structural restrictions at the detected minimizing states.
