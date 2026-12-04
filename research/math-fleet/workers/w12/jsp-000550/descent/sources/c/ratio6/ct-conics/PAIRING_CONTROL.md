# End-to-end Fisher pairing control on the class-304 quartic

The finite-support computation in SECOND_REDUCTION.md returns the expected sign \(+1\) when the second argument is the identity Selmer class. It uses the first quartic of the intended pairing, the same unramified character, and the same four exceptional local points.

Take \(R=2H_{40}\) on \(E_{40}\) and build the tangent quartic twisted to \(E_{43}\). The Kummer class of a double is zero. Its normalized quartic has leading coefficient of squareclass \(\chi\). Take Fisher's first and third quartics both equal to \(g_{304}\). For each available form the program checks its quadratic Hessian factor \(H^2=zG\), then computes an exact compatible square root of the product of the three cubic covariants.

The cubic square root uses arithmetic over the degree-15 base field. Given a square \(d\) in the relative cubic, choose \(n^2=N(d)\), put \(t=\mathrm{Tr}(d)\) and \(e_2=(t^2-\mathrm{Tr}(d^2))/2\), and solve
\[
 (T^2-t)^2-8nT-4e_2=0.
\]
For a square root \(w\) of norm \(n\), the trace of \(w\) is one of these \(T\). Its second symmetric function is \(S=(T^2-t)/2\). Cayley–Hamilton gives \(w=(Td+n)/(d+S)\). A scalar input can be handled directly. The program verifies the reconstructed square in the cubic itself.

Fisher's resulting coefficient of \(\phi^2\) is a nonzero binary quadratic. Dividing it by its leading coefficient changes the algebra by a constant class, whose global Hilbert-symbol product equals one. The nine coefficients on the three projected coordinate planes generate a principal fractional ideal. The computation checks this by exact HNF equality with a single field element. All four exceptional local evaluations have valuation zero, as do their content corrections. The product is \(+1\).

The nonprincipal ideal branch is checked separately on genuine inert primes. The degree-one prime numbered two over 47 differs from the first prime over 23 by a principal ideal. An exact HNF equality proves that relation, and an odd-residue square test gives their common Artin sign \(-1\). Each reported ideal equivalence has a directly checked field element.

The intended second argument \(h_{40}\) on \(E_{43}\) represents a separate Selmer class. This control evaluates only the pairing with the zero class. The intended sign still requires the third quartic or an alternative pairing computation.

## Replay

Append pairing_control.gp after second_reduction.gp and finite_support.gp in the command in CLASS304_QUARTIC.md. Compare the entire output against pairing_control_receipt.txt and require empty stderr.
