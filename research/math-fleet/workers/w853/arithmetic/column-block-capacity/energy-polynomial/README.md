# Sharp polynomial stabilization at every displacement energy

Write A(n,e) for the number of permutations of n labels with sum of squared displacements 2e. The Toeplitz order is n+1. For every e≥1 the count is polynomial P_e(n) for every integer n≥e. This threshold is sharp in every energy: P_e(e−1)−A(e−1,e)=(−1)^e. The degree is e with leading coefficient 1/e!.

Split at each invariant proper initial segment. Fix the resulting ordered list of nonidentity indecomposable blocks, with total length S, total half-energy e, and j blocks. Singleton gaps can be inserted in binom(n−S+j,j) ways when n≥S. An indecomposable block of length m≥2 crosses every proper cut at least once to the right and once to the left. The sum of absolute displacements is therefore at least 2(m−1). Their squares dominate it, giving half-energy k≥m−1. Equality forces every displacement to be zero or ±1. Inspecting the first remaining position shows that such a permutation has only isolated fixed points and disjoint adjacent transpositions. The single indecomposable equality case is an adjacent transposition.

Consequently S−j≤e, with equality only for the ordered list of e adjacent transpositions. Sum the binomial polynomials over the finitely many lists. At n≥e every top argument is nonnegative, hence gives the actual count even when the list is too long to fit. At n=e−1 only the unique equality list acquires a negative top argument. Its polynomial value is binom(−1,e)=(−1)^e and its actual count is zero. The only degree-e term is binom(n−e,e).

## Leading families

For e≥5, subtracting the following expression from P_e leaves degree at most e−5:

    binom(n−e,e) + 2(e−2) binom(n−e+1,e−2)
    + (e−3) binom(n−e+2,e−3) + 2(e−4)² binom(n−e+2,e−4).

The nonidentity primitive counts at half-energies 1 through 5 are respectively 1,0,2,1,2, with lengths 2, absent, 3, 3, 4. The two cost-3 blocks are the 3-cycles, and the cost-4 block is reversal of length 3. The span inequality above reduces this small classification to at most six labels. With j=e−4 blocks one has either a single cost-5 block or two cost-3 blocks, both with S=2j+2. The number of choices is 2j+4 binom(j,2)=2j². The terms for j=e−2,e−3 follow by placing one cost-3 or cost-4 block. There is no j=e−1 family.

## Reproduction

Run `node verify.cjs`. One dynamic program prices squared displacements and prunes using the optimal sorted completion. The second charges v−u whenever the next label v precedes a smaller still-unused u. Swapping adjacent inverted labels reduces both the half-displacement sum and the total weighted inversion count by v−u, proving equality of these energies. Each used-label set equal to an initial segment gives the complete histogram at that smaller order. Both algorithms separately count all 10,302 coefficients through 101 labels and energy 200. Unique direct-sum factorization recovers the primitive blocks, and their length bound permits all larger orders to be generated. Direct brute force through eight labels independently checks the low primitive counts. Finite differences check all first exceptional orders and the leading terms through e=100. The order-32 low total through energy 184 is 1,024,748,670,143,007,842. At order 47 the energy-124 population is 398,048,303,037,292,172,602. These enumerations specify how many labelings require each permanent comparison.
