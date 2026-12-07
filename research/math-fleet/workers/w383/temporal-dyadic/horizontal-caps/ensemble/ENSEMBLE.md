# Temporal recovery of horizontal caps and an exact finite ensemble

For height h≥1 define R_h at age a by requiring the sites 0,…,h−2 to be black (an empty core is allowed), together with a black cell at h−1 or h. Let R(a) be the largest qualifying height when it is finite, and let G(a) be the number of consecutive white center cells immediately after age a. In the singleton orbit all these quantities are defined. Then
$$
  \operatorname{Cap}(a,h)
  \quad\Longleftrightarrow\quad R_h(a)\ \text{and}\ c(a+1)=\cdots=c(a+h)=0,
  \qquad K(a)=\min(R(a),G(a)).
$$
In particular R(a) can be evaluated from the center and its right side at a, and these data evolve from the initial right half and earlier center bits. No access to the negative sites of the current row is needed in this temporal test.

Indeed the negative h input cells, in the order −1,…,−h, determine the next h center values by a triangular bijection once the nonnegative half is prescribed. The farthest initial bit in the cone of time j appears by XOR with a function of inputs strictly to its right. If R_h holds, setting all h negative inputs black produces a cap, hence h future white samples. This is the unique such setting of the h bits. If the right run from site zero has L leading black bits followed by a white, then R(a)=L+x(a,L+1). These identities specialize left-permutive trace recovery, whose underlying bijection is established in the sponsor kit.

## Exact finite comparison centered on the singleton's right half

Fix the black at site zero and white cells to its right. For age horizon N≥1 choose every assignment of the 2N−1 bits at sites −2N+1,…,−1, giving each assignment equal weight. All farther-left initial cells may be white. For t≥1 and t<N the whole marginal tail of the cap height is
$$
 \Pr[K(t)\ge h]=
 \begin{cases}
 (3/2)4^{-h},&1\le h<t,\\
 2\cdot4^{-t},&h=t,\\
 (1/2)4^{-t},&h=t+1,\\
 0,&h>t+1.
 \end{cases}
$$
At t=0, K is 0 or 1 with equal probability. The exact finite total over all assignments and ages is
$$
 \sum_{\eta}\sum_{0\le t<N}K_\eta(t)
 =\frac{(3N+1)4^{N-1}-1}{3}.
$$

The rightmost signal at t is the black at t. Every finite segment ending by t−1 inside the random-input cone consists of independent fair bits: asking for its outputs prescribes a triangular invertible function of its distinct leftmost input bits. For h<t the solid core has 2h−1 independent fair sites and the two fringe sites are independent fair bits, giving the first case. At h=t the fringe contains the permanent rightmost black. At h=t+1 the fringe again contains that black; all 2t+1 core sites are random. No larger cap is possible because both fringe sites would lie to the right of the support. All initial inputs used in these evaluations lie to the right of or at −2N+1. Summing over h gives E K(t)=1/2+(1/2)4^(−t) at t≥1.

An independent derivation uses the cap balance. The white count W(N) is binomial with parameters N−1 and 1/2, since the initial center is black and each later center sample uses a fresh independent leftmost input. The nearest-black distance at N satisfies Pr[d(N)≥h]=2^(−(2h−1)) for 1≤h≤N and zero for larger h. Its expectation is (2/3)(1−4^(−N)). Thus E[W(N)+d(N)] agrees exactly with the direct cap tail sum. For arbitrary u≥0, integer 0≤v<N and N>1, the raw cap sum S(N) satisfies
$$
 \Pr(|S(N)-N/2|\ge u+v+1/2)
 \le 2\exp(-2u^2/(N-1))+2^{-(2v+1)}.
$$
This follows from Hoeffding for W(N) and the endpoint tail bound. Independence of W(N) and d(N) is unnecessary.

The deterministic all-white choice of the negative initial bits is precisely the prize orbit. Since the finite ensemble mean differs from N/2 by less than 1/2, the cap equivalence reduces the registered H2 exactly to sublinearity of the difference between that **one** fixed assignment's cap sum and the displayed ensemble mean. Typicality of random assignments supplies no such implication for the distinguished assignment.

The executable compares both formulas against every one of 699,050 finite assignments over horizons 1 through 10, including all 524,288 at N=10. At that horizon the total cap weight is 2,708,821 and the sum of the endpoint distances is 349,525. The center histogram, all marginal cap tails and every individual finite cap balance are checked.

The prior fair-coin center theorem, arbitrary fixed right-half version, concentration and leftmost-input independence are in the sponsor's [RandomConfigurations.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/46066f978db53af2857705061b9e08fad91203bb/equivalents/Rule30Equivalents/RandomConfigurations.lean) and [Mixing.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/46066f978db53af2857705061b9e08fad91203bb/equivalents/Rule30Equivalents/Mixing.lean). The observable computed here is the capped horizontal white-triangle source with its exact right-front corrections.
