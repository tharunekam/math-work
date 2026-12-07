# A sparse infinite ordinary B₃ row with rigid mixed relations

Take red anchor \(0\), blue anchor \(1\), and sites
\[
 R_j=16\cdot 7^j,\qquad B_j=24\cdot 7^j+1,\qquad j\ge0 .
\]
The colors alternate in increasing rank. This row is ordinary \(B_3\). Its integral mixed \(2+2\) four-sum group is free of rank five with a common rational asymptotic slope for the two colors. Moreover, over every reduced commutative coefficient ring *all red sites of exponent \(\ge2\) receive one value and all blue sites of exponent \(\ge2\) one value* under every marking for which the marks and their squares both preserve the mixed four-sums. Yet there are only \(2L-3\) genuine mixed comparisons on the anchors and the first \(L\ge2\) exponents, and none has both four-words squarefree. The largest site grows exponentially in rank. Thus the full integral and field rigidity of the cubic deformation theorem can hold in the absence of its dense nonlinear comparison counts.

## Reading the digits

Modulo 8 a triple sum records the number of blue summands. Subtract this number and divide by 8. A red site at exponent \(j\) gives \(2\cdot7^j\), a blue site gives \(3\cdot7^j\), and either anchor contributes zero. A pure-color triple is unique by dividing by its common digit and reading base 7 with digits at most three. For two red and one blue the possible raw digits are \(0,2,3,4,5,7\), each with unique local counts. A carry, necessarily a digit 7, consumes all three non-anchor summands at one exponent. Its expansion has a lone 1 at the next exponent, while any carry-free representation has no digit 1. For one red and two blue the raw digits are \(0,2,3,5,6,8\); the only carry consumes all summands and yields two adjacent digits 1. After local counts are recovered the prescribed colors recover the anchor multiplicities.

For a mixed four-word with two sites of each color, the possible raw digits \(0,2,3,4,5,6,7,8,10\) again determine their local counts individually. At most one digit carries, consuming at least three summands. A digit 7 at \(j\) consumes two red and one blue. If the remaining blue is at \(j+1\), the canonical expansion is a single 4 at \(j+1\) and agrees with two red there and two blue anchors. If the blue is elsewhere or an anchor, the canonical expansion has a 1 at \(j+1\) and possibly a 3 elsewhere. A digit 8 at \(j\) consumes one red and two blue. The remaining red at \(j+1\) produces 1 at \(j\) and 3 at \(j+1\); otherwise the two adjacent 1s specify the carry, with possibly one 2 at another exponent. A digit 10 consumes all four and yields 3 at \(j\) and 1 at \(j+1\), whose unique raw realization is that same 10. Comparing these expansions gives exactly two families of nontrivial comparisons.

For any abelian-group-valued marking put \(r_j=f(R_j)-f(0)\), \(s_j=f(B_j)-f(1)\). The corresponding complete relations are
\[
 2r_j+s_j+s_{j+1}=2r_{j+1},\qquad
 2r_j+s_j+s_{j+2}=r_{j+1}+r_{j+2}+2s_{j+1}.
\]
The second comparison matches the 7-carry with its spare blue at \(j+2\) against the 8-carry at \(j+1\) with spare red at \(j+2\). On \(L\) exponents there are \(L-1\) tests of the first type and \(L-2\) of the second. Repetition occurs in each of them.

The two anchor values and \(r_0,s_0,r_1\) are free integral choices. Indeed \(s_1=2r_1-2r_0-s_0\) and for \(n\ge1\) the two original relations are equivalent to
\[
  r_{n+1}-r_n=4s_n,\qquad s_{n+1}=7s_n .
\]
For example substitute the first family at \(n+1\) into the second at \(n\), then use the first at \(n\) to obtain \(r_{n+2}-r_{n+1}=4s_{n+1}\). Conversely these recurrences and the initial condition give both families, with no division. This proves the rank-five presentation. Over the reals, \(s_n=7^{n-1}s_1\) and \(r_n=r_1+\frac23(7^{n-1}-1)s_1\) for \(n\ge1\). Both deformations consequently have the same physical slope \(s_1/168\) and a bounded remainder; the slope is a rational vector in the universal group coordinates.

## A universal square obstruction on the sparse row

Let the marks lie in a commutative ring and also preserve the mixed equations after squaring. Write \(\widehat r_n=f(R_n)^2-f(0)^2\) and \(\widehat s_n=f(B_n)^2-f(1)^2\). They obey the same recurrences. From \(\widehat s_2=7\widehat s_1\) and \(s_2=7s_1\), expansion gives \(42s_1^2=0\). Write \(x=f(R_1)\), \(y=s_1\). The next two red values are \(x+4y\) and \(x+32y\). The identity \(\widehat r_3-\widehat r_2=7(\widehat r_2-\widehat r_1)\) gives
\[
 (x+32y)^2-(x+4y)^2-7((x+4y)^2-x^2)=896y^2=0.
\]
Subtracting 21 times the first square constraint yields \(14y^2=0\). In a reduced ring this implies \(14y=0\). For \(n\ge2\), both consecutive marked differences \(4\cdot7^{n-1}y\) and \(6\cdot7^{n-1}y\) vanish. Thus the two tail colors are individually constant, uniformly over all reduced rings.

This example provides an infinite all-relations stress test for [UniversalParabolaAlgebra.md](UniversalParabolaAlgebra.md). Exact eight-distinct-site density is a further restriction supplied by [RainbowPowerCovariance.md](RainbowPowerCovariance.md). The native verifier enumerates all mixed fibers and checks its predicted two families against every actual comparison up to 30 exponents, including all 41,664 unordered triples of the 62-site row.
