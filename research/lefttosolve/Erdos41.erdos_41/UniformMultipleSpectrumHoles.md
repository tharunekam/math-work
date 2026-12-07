# A uniform hole among 451 multiples for the union of two B₃ spectra

For arbitrary ordinary B₃ sets B₁,B₂⊂ℝ, positive scalars r₁,r₂, and d>0, some 1≤m≤451 obeys

    r₁md∉D_(B₁) and r₂md∉D_(B₂).

The same fixed list of 234 integers m≤451 suffices in every instance. The endpoint 451 is the least length forced by the two elementary forbidden patterns used here: there is a two-colouring of [1,450] with neither a monochromatic doubling edge nor a monochromatic product of two Schur triples. This lower colouring is an arithmetic witness; it does not assert that two B₃ spectra cover those first 450 multiples.

## The two forbidden patterns and the replay

Suppose each tested m could be assigned a colour whose scaled spectrum contains md. Within each colour x and 2x cannot both occur, by three-sum uniqueness. Thus the bit at n is the bit at its odd part, complemented once per factor 2. Also in any colour there cannot be all nine numbers t·{a,b,a+b}·{c,e,c+e}, since such a product is excluded from every full B₃ spectrum. The independent positive scales and d multiply all nine labels in a colour by a common factor and preserve this obstruction. [NineSchurGapProducts.md](NineSchurGapProducts.md) · [NineSchurGaps.lean](NineSchurGaps.lean)

The certificate stores 682 concrete grids with products ≤451. Each grid gives two clauses, expressing that not all its colours are false and not all are true, after the forced dyadic complement reductions. Clause orientations may both be globally reversed during normalization without changing the pair of constraints. For each of the 894 derived clauses the file records an earlier clause and a sequence of earlier resolution partners with explicit pivot literals. Every resolution deletes complementary pivots and unions the remaining literals. The final clause is empty. Thus no colouring meets all the assumptions. Halve every even label used by these grids until it reaches its odd part; the union of the resulting chains has only 234 members. Coverage of precisely this union suffices to infer all requisite dyadic complement equalities.

The same file contains an explicit 450-bit lower colouring. The replay tests every doubling edge and enumerates every two positive integral Schur triples whose product fits the interval, allowing equal smaller entries. This enumeration covers every positive real-scaled product pattern with integral entries as well. Indeed in any positive integral rank-one matrix take the first column and divide it by the gcd of all its entries. Each remaining column is an integer multiple of that primitive integer vector by Bézout's identity. A multiplicative product of two Schur triples with all entries integral therefore factors as a product of integral Schur triples, since its row and column addition equalities survive the separate rescalings.

Run `node two-spectrum-451.js` beside the JSON file. The exact checker result is

    {"upper":451,"lower":450,"grids":682,"leaves":1364,"derived":894,"resolutions":5884,"lowerGrids":109968}

The replay reconstructs all leaves from integer products, verifies each resolution, verifies the empty clause, and checks the lower colouring directly. The computational upper proof does not need trust in the SAT search used to find it. [Arithmetic certificate](two-spectrum-451.json) · [Standalone replay](two-spectrum-451.js)

## Finite unions at every number of colours

For each k there is an L(k) independent of the target sets, their dilations and d such that no union of k dilated full B₃ gap spectra covers the first L(k) positive multiples of d. To see this, let S(r) denote any finite upper bound for Schur's r-colour theorem, so every r-colouring of [1,S(r)] has a monochromatic x,y,x+y. Put M=S(k) and L(k)=M S(k^M). Under a supposed covering, colour each integer by a covering target. Colour x≤S(k^M) by the length-M list of colours at xy, 1≤y≤M. There is a Schur triple with identical lists; inside that common list a further Schur triple has constant colour. The nine products are all the same colour, impossible. In particular no finite union of multiplicative translates of a fixed spectrum is multiplicatively thick. Applying this result to further finite dilations shows that finite unions of such spectra are never multiplicatively piecewise syndetic. The separate sharp multiplicative upper-density bound for two spectra is 2/3. [MultiplicativeGapBanachDensity.md](MultiplicativeGapBanachDensity.md)

These restrictions are statements about full gap coverage and leave the positive-liminf cubic B₃ problem open.
