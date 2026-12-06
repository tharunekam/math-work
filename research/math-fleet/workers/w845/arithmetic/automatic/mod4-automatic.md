# An automatic first-row lift for the nine-factor product

Let Q be the signed product of the factors of weights 2 through 9, P=1/(1−X), and C a power series with coefficients in {−1,0,1}, C(0)=1. Assume its parity agrees with the ordinary nine-part partition counts. Write the first row as P−2U, where U has coefficients 0 or 1. There is an explicit form of the unique signed first-row lift modulo four.

Put H=(PQ−C)/2 coefficientwise in the integers. This is possible because all signs equal one modulo two. The congruence (P−2U)Q≡C mod 4 is equivalent to UQ≡H mod 2. In ℱ₂[[X]], all signed factors reduce to ordinary geometric series. Therefore Q⁻¹=∏_{k=2}^9(1−X^k), and

    U ≡ H ∏_{k=2}^9(1−X^k)  (mod 2).

The constant of H is zero. The unique bit representative of each coefficient of the right side gives the first-row sign 1−2u_n, with constant +1. Thus each n needs the following **24** offsets in [0,44] from the sequence of half-differences modulo two. Ignore negative indices.

    0, 2, 3, 4, 7, 8, 9, 13, 15, 16, 18, 21,
    23, 26, 28, 29, 31, 35, 36, 37, 40, 41, 42, 44

## Effective automaticity in the same base

Fix any integer b≥2. Suppose the eight row sequences and C are b-automatic. Any finite-output digit automaton can be presented in least-significant-digit form by taking the finite collection of its b-kernel states. For a most-significant-digit machine one can obtain these states by closing its output function g on the finite state set under g(q)↦g(δ(q,d)). Terminal output evaluates the resulting function at the starting state. Leading zeroes are padded consistently.

The coefficient matrices in digit-flatness.md for the first row all plus and the eight other signed rows give PQ a finite integral representation. Reduce its matrices modulo four and close the observed row e under right multiplication by T_d. This finite row orbit presents an automaton for [Xⁿ]PQ modulo four. Each state reachable in its product with the target automaton represents a common string of least significant digits. Their terminal outputs have the same parity. Subtract the second from the first modulo four and divide the resulting 0 or 2 by two. This gives an automaton for h_n=[Xⁿ]H mod 2. It also verifies the parity assumption for every n by traversing all reachable product states.

To implement a shift h_{n−s}, use states (q,s) and a zero extension at negative indices. For a digit d choose r∈[0,b−1] congruent to d−s and put t=(s−d+r)/b. The transition is (q,s)↦(δ(q,r),t), by bn+d−s=b(n−t)+r. The borrow obeys 0≤t≤s for s≥1 and equals zero for s=0. At the empty input, a positive borrow returns zero. Since the final sum is over ℱ₂, duplicated (state,borrow) pairs cancel. The resulting finite subset automaton, followed by its output map u↦1−2u, produces the unique lifted signed first row. Its size may be substantial. The code's optional state cap reports an incomplete computation when exceeded.

Consequently a search can specify eight automatic rows and a compatible automatic ternary target, generate the missing row, then test the actual integer product by the independent all-degree invariant in digit-flatness.md. Any globally flat product so obtained must equal C coefficientwise because −1,0,1 represent distinct residues modulo four. The congruence alone allows larger coefficients, such as 3, and supplies no nine-row solution.

## Checks

Apply X↦−X to David S. Newman's four-factor period-24 example: the first, second and fourth rows alternate, and the third is all plus. Starting from the last three rows and the transformed target, the algorithm gives 33 modulo-four states, 33 half-difference states and 41 first-row states. Minimization gives three states. A separate product-automaton check proves equality of its output with (−1)ⁿ at every n. The independent integer flatness verifier accepts a 21-vertex certificate for the reconstructed product. Newman's example appeared in his 2013 MathOverflow question at https://mathoverflow.net/questions/151173.

For the nine-factor W845 finite record (seed blob 3e9fd0ff2e81227d446a0685364e9add423ff245), direct integer convolution and the 24 shifts recover every first-row sign through degree 135 from the other eight rows and target. A changed compatible ternary target gives the correct residue at all 136 coefficients. An incompatible parity is rejected. These finite checks exercise the formula independently of the four-factor all-degree check.

Run `node digit-mod-four-lift-tests.js seed135-signs.json` alongside `digit-flatness.js` and `digit-mod-four-lift.js`.
