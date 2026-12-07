# Odd-rank simplex density

Let p be the density of an extremal r-graph on n vertices omitting the complete (r+1)-vertex r-graph. Put D=n−r+1. The variable r is odd and n≥r+2.

The two-layer finite moment cancels to

    D [r(r+2)p² − (r+2)(r−2)p − r] ≤ 2(r+2)p − r.

At order n take an actual maximizing family and apply the physical parity and adjacent-face moment bound. With C=choose(n,r), A=choose(n,r−1), K=D−2 and t=D−1 the necessary identities are rC=AD, 2 choose(t,2)=tK and (r+1)(r+2) choose(n,r+2)=CtK. Positivity of A,C,K permits cancellation. The accompanying exact integer diagnostic checks the multiplicative identity on 3,359 rank/order/count samples.

For any registered limiting density d, edge density is at most one. A positive value of r(r+2)d²−(r+2)(r−2)d−r would make the left side grow without bound. Hence d is at most ((r−2)+sqrt((r−2)²+4r²/(r+2)))/(2r). The polynomial at 1−1/r is (r−2)/r and is strictly increasing thereafter for r>2. This improves the basic simplex de Caen endpoint. It gives an upper bound. The exact registered extremal density remains open. The Lean files are proof candidates pending upstream-pinned compilation.
