# Sparse halves for every graph mapping to a closed cyclic host at minimum degree one third

For every \(k\ge1\), let \(C_k\) be the graph on \(\mathbb Z/(6k)\) with connection differences \(\{\pm k,\ldots,\pm(2k-1)\}\). If \(G\) is a finite graph on \(n\) vertices admitting a homomorphism to any \(C_k\) and \(\delta(G)\ge n/3\), then
\[
                  \min_{|S|=\lfloor n/2\rfloor} e_G(S)\le n^2/50 .
\]
There is no surjectivity or maximality assumption. More generally all real probability weights on an arbitrary occupied support with neighbourhood weights at least \(1/3\) at its occupied sites admit a true half with unordered edge mass at most \(1/50\). If the image contains a full positive column then the weighted inequality is strict.

In particular, by the [six-landmark threshold-order theorem](../C6-threshold-order.md), the entire closed-degree six-landmark branch in which all three outer diagonals are empty has a sparse half. The normal form in that result allows arbitrarily many mixed and partially occupied levels. No fractional matching or regularity assumption is needed for this consequence.

## Completing the partial columns

A column consists of a six-cycle of sites with their phases taken modulo three. Between two ordered columns all edges go from an earlier phase to its later cyclic successor. Push vertex weights to the image and fill in the host edges. All occupied degrees are at least \(1/3\); an upper bound for this larger weighted graph pulls back. In each partial column orient the remaining cycle edges in cyclic order. It is acyclic, so replace it by a topological ordering of singleton sites with their original phase labels. This keeps every old edge and only adds possible forward successor edges. With each full column kept intact, the resulting ordered graph is again a subgraph of a cyclic host, now with one column for each singleton or full six-cycle. It is triangle-free and all occupied degrees still satisfy the lower bound. This step does not require the old support to have been saturated.

Let \(\rho\) be its normalized average degree, \(\alpha\) its independence ratio, and \(\beta\) its sparse-half minimum. If \(\alpha>2/5\), Razborov's Theorem 3.6 gives a strict sparse half, or there is an independent half. Henceforth \(\alpha\le2/5\), so all degrees are at most \(2/5\). At a full column the six degrees sum to two and each is at least \(1/3\), so all equal \(1/3\). Subtracting the opposite equations gives equality of the two opposite capacities in each phase. If any full column has mass at least \(1/2\), the [heavy six-cycle theorem](Arbitrary-heavy-six-cycle.md) already gives \(399/20000\). If none is full, the ordered word maps to an Andrásfai graph with its exact forward rule and the [common interval theorem](../Five-cycle-stability.md) gives \(\rho^2/8\le1/50\).

## The extra saving at a full column

Use the physical mass-circle seam of [the midpoint lemma](Cyclic-midpoint-seam.md), and select its half interval. Put \(D=\rho-1/3\ge0\). If the terminal point is a boundary or there is no ambiguous full source, the upper bound is \(\rho^2/8\). If a full column is present then its positive mass of exact-degree rows ensures \(\rho<2/5\).

In the remaining case write \(M\) for the mass of the ambiguous source phase, \(m\) for the terminal phase mass at the same column, and \(p\) for the total mass of that column. Its three phase-atom midpoints are exactly \(1/3\) apart in the mass-circle order. Indeed, for adjacent phases \(i,i+1\) the forward distance of these midpoints equals
\[
              V_i-L_i+L_{i+1}+(m_{i+1}-m_i)/2,
\]
where \(L_i\) is the phase mass before the column. This is exactly the degree of either full site of phase \(i-1\), as one sees by counting earlier, later and same-column neighbours; hence it is \(1/3\). Thus the midpoint frontier \(R\) on the entire source atom is its own centre plus \(1/3\). In the notation of the midpoint lemma the primitive increases across this source by \(M(1/3-b)=MD/2\), for \(b=(1-\rho)/2\). Its value at the source midpoint is therefore at least \(M^2/8+MD/4\), using its nonnegative value at the left end. The actual interval half satisfies
\[
           \beta\le\frac18\big(\rho^2+(2M(m-D)-M^2)_+\big).
\]
All quantities concern the source and terminal atom of this one physical half. It suffices to handle that particular column, using a different physical half if it gives a better bound.

Write its phase masses in decreasing order \(x\ge y\ge z\) and put \(u=x+y\). Since \(M+m\le u\),
\[
      (2M(m-D)-M^2)_+\le (u-D)_+^2/3
\]
by maximizing \(2M(u-D)-3M^2\) on \(M\ge0\). The \(p\) mass of tight rows gives \(\rho\le2/5-p/15\le R_u=2/5-u/15\).

For \(u\le49/200\), the function \(\rho^2+(u-\rho+1/3)_+^2/3\) increases on \(\rho\ge1/3\) in the range used here. It suffices to bound
\[
        I(u)=\frac18\left[\left(\frac25-\frac{u}{15}\right)^2
                     +\frac13\left(\frac{16u-1}{15}\right)_+^2\right].
\]
This is convex. The right endpoint equals \(4315459/216000000\). The two endpoint values satisfy \(I(0)=1/50\) and \(I(49/200)<1/50\). Every full column has \(u>0\), giving strict inequality over the whole first interval.

## A second physical half for larger phase pairs

The three outside classes \(O_x,O_y,O_z\) consist of vertices joined to precisely the indicated opposite pair. The class \(O_z\) is independent and has mass \(o=1/3-u/2\) by the full degree equations. Let \(B\) consist of all of the \(x\)-pair, all of the \(y\)-pair, and all of \(O_z\). Its total mass is \(1/3+u/2\). Its only internal edges are the matching between the two shell phases, of mass \(xy/2\). The weighted sum of degrees of its members is at most \(u/3+(2/5)o\).

For \(49/200\le u\le1/3\), select all of \(B\) and the same fraction \(\lambda=(1/3-u)/(4/3-u)\) of everything outside it. This is a true half. Expanding the energy of the vector \(\lambda\mathbf1+(1-\lambda)\mathbf1_B\) gives
\[
   (1-\lambda)^2 e(B)+\lambda(1-\lambda)\sum_{v\in B} w_v d(v)
                         +\lambda^2\rho/2 .
\]
Using \(xy\le u^2/4\), \(o=1/3-u/2\) and \(\rho\le R_u\), this is at most
\[
 H(u)=\frac{u^2/8+(1/3-u)(2/15+2u/15)+(1/3-u)^2(1/5-u/30)}
                     {(4/3-u)^2}.
\]
The exact gap satisfies
\[
       5400(4/3-u)^2(1/50-H(u))=-168+932u-1047u^2+180u^3 .
\]
Its value at \(49/200\) is \(56371/400000\). Its derivative is at least \(932-2094/3=234\) on \([49/200,1/3]\). This proves strictness throughout the second interval.

Finally suppose \(u\ge1/3\). For any two phases of masses \(a\ge b\) with \(a+b\ge1/3\), take all of the \(a\)-pair and the exterior class of the third phase. Their union is independent of mass \(1/3+(a-b)/2\). If needed add mass from the \(b\)-pair to reach exactly one half; the pair-sum condition guarantees this fits. The resulting cost is at most \(a(1/3+b-a)/4\). If \(x+z<1/3\), the same independent sets give \(x-z\le2(\alpha-1/3)\le2/15\), so \(x<7/30\). Choose \(a=x,b=y\) and obtain a cost below \(7/360<1/50\). If \(x+z\ge1/3\), choose \(a=x,b=z\). Since \(z\le(p-x)/2\),
\[
  \frac{x(1/3+z-x)}4\ \le\
       \frac{x(1/3+p/2-3x/2)}4\ \le\ (1/3+p/2)^2/24
           \ \le\ (7/12)^2/24<1/50
\]
using \(p\le1/2\). This exhausts all possible full columns.

For a finite graph distribute the selected mass back to the fibres and round by concave two-coordinate transfers. At most one fractional vertex remains; dropping it gives a floor half. The construction and scalar comparisons apply unchanged to real capacities. [Razborov, Theorem 3.6](https://people.cs.uchicago.edu/~razborov/files/halves.pdf).

The [standalone replay](verify_all_cyclic_images.mjs) evaluates the exact scalar comparisons with integer fractions and checks the degree identities and physical selectors against the original cyclic adjacency rule. Its [deterministic receipt](all-cyclic-images-replay.json) records the sample counts.
