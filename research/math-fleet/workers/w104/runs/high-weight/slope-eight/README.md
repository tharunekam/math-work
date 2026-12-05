# Inverse-base torus slope eight

Let Q=2ᵐ. Consider the unit exponent with residue −1 modulo Q−1 and residue ±8 modulo Q+1. Frobenius rotation of the output and relative conjugation preserve differential uniformity. The rotated representative tested here is d=7Q−9, with residues −2 and −16. Off zero its value at x is (x^Q)⁷/x⁹.

W23's [two-pole theorem](https://github.com/tharunekam/math-work/blob/42ffba824ab222d69075213e8075fc2541c52a96/research/math-fleet/workers/w23/runs/20261204-a401119/inverse-index/FROBENIUS-SLOPES-GEOMETRIC-OBSTRUCTION.md) already proves an obstruction at non-real outputs for m≥150, on taking k=3. For even m the [exact real-output mass identity](../even-slopes/REAL-OUTPUT-MASS.md) gives (1+gcd(9,Q−1))Q inputs at real outputs. Every output of a permutation derivative is nonzero and every occupied fiber has even size. This forces at least six inputs at a real output in every positive even half-degree. For odd m the trace-one pair map has square h↦h⁹, which is injective because gcd(9,Q−1)=1. All real derivatives then come from the base and trace-one slices, with at most two inputs apiece at any output. A six-point witness in odd half-degree must be non-real.

The finite search targets the odd half-degrees less than 150. A witness in GF(2²ˢ) persists in every odd-index extension of half-degrees because Q≡2ˢ modulo 2²ˢ−1 there, and a non-real output remains non-real. It suffices to check s=9 and every prime between 5 and 149 inclusive. The field GF(4) already gives uniformity four in half-degree one. At m=3 the exponent is an inverse rotation in GF(64), also of uniformity four.

## Computing and replaying the finite witnesses

Use the quadratic basis ω²+ω+1=0, irreducible over the base because m is odd. For input x=A+Tω put z=x²+x and v=x^Q=x+T. Define E₀=0, E₁=w, Eⱼ=w(Eⱼ₋₁+Eⱼ₋₂). At w=1/z this equals x⁻ʲ+(x+1)⁻ʲ. Expansion of v⁷/x⁹ gives the pair equation

    f(T,z,b)=b z⁹+Σᵢ₌₀⁷ Tⁱ z⁹ Eᵢ₊₂(1/z)=0.

The swapped equation is f(T,z+T²+T,b+1)=0 on the output line b=r+ω. The stored term list is the coefficient table for the trace resultant, expressed in T and b²+b after removing the factor T⁴⁹; the remaining T degree is 113. The discovery code uses it only to find candidate inputs. For each recovered base root T and z=X+(T²+T)ω the absolute-coordinate equation A²+A=X+T² is solved by the odd-degree half trace. The small-degree fallback checks all non-real output bins directly.

The independent Python verifier uses binary long division and powering by the actual exponent 7Q−9 for all six inputs. It verifies irreducibility of every binary base polynomial, distinctness of the six inputs and non-reality of every output. A discovery error or an extraneous resultant root therefore cannot certify an incorrect obstruction. Each CSV row encodes m, the binary polynomial modulus, output, three input representatives and the discovery trial. The packed value A+Tω has A in the low m bits and T above them. The workflow combines the complete set of separately verified rows and checks divisibility coverage through 149.
