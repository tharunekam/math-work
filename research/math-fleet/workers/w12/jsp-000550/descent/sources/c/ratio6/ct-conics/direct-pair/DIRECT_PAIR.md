# Two compact quartics for the actual pairing

The Magma input passes the normalized quartics for the classes \(c=304\) and \(h_{40}\) over the degree-15 pair field directly to CasselsTatePairing. This intrinsic uses a base-field conic and local Hilbert symbols and returns an integer in \(\{0,1\}\). The coordinates are independent of the outstanding reciprocal norm witnesses. [Official Magma V2.30-1 documentation](https://docs.magma-maths.org/v2.30-1/ArithmeticGeometry/EllipticCurvesOverQAndNumberFields/mordell-weil.html)

Let \(f=g_{304}\) from the first conic certificate. The data contains an invertible matrix \(L=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)\). The verified first form is \(f(as+bt,cs+dt)/\det(L)^2\) in homogeneous coordinates. This square scaling gives an isomorphic genus-one curve with the same quartic invariants. The second form is exactly the previously verified twisted tangent quartic at \(H_{40}\). The source checks both polynomial identities, invertibility and equality to the original invariants.

To replay, begin in the parent ct-conics directory and append direct-pair/verify.gp after second_reduction.gp in the existing first-quartic replay command. Compare the complete output with direct-pair/receipt.txt and require empty stderr. The data and replay establish the two inputs; they do not determine the sign.
