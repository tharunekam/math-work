# Independent SemiprimeCarry source review

**PASS for ordinary mathematics and static source/transport review. Compilation is not claimed.**

Source: `0aa65ba35e5617dfa3fc348671f61b493a2fd67862de4d182b3d466e70e77bd7`. Guard: `fc1e2f358ba97de89a5faa2f555f6c9ddb4bbf67f2094816285c997ac4baab90`.

The proof first turns a units-digit doubling carry into a positive central-binomial valuation, then transfers that carry through the checked prime-power block identity. For t=q-p, the strict corridor gives c*t<p, p<2*c*t, and 2*c*t<q. These inequalities identify the two cofactor residues as c*t modulo p and q-c*t modulo q, both producing carries. The shift c-1 lies below both primes. Natural subtraction and c=1 are handled by explicit positive bounds.

The checked BoundaryCarry prefix is byte-identical. The selected public theorem and named root-qualified guard are faithful. The deployed adapter policy and assembly pass. No simultaneous-factorization endpoint or complete window payment is assumed or asserted here; the full-window composition must add those hypotheses explicitly.
