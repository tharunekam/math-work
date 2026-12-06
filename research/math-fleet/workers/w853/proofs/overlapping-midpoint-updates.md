# Adjacent overlapping midpoint corrections

Let \(D_{ij}=|i-j|\) and let \(L_k\), supported on \(k,k+1,k+2\), add 1 on the two nearest edges and subtract 2 on the outer edge, in both orientations. If \(0\le k\le n-4\), then
\[
 \operatorname{per}(D+(L_k+L_{k+1})/2)>\operatorname{per}(D+L_k/2).
\]
The two corrections here share two sites. Their reflected order gives the same conclusion.

Multiply all entries by 2. Inside the four-site block indexed locally by \(i=0,1,2,3\), the two scaled matrices have, on edges \(01,02,03,12,13,23\) in this order, weights \((3,2,6,3,4,2)\) and \((3,2,6,4,2,3)\). Write \(E\) for the remaining sites, \(B=2D_E\), \(X=\operatorname{diag}(x_e)\), \(Z=\det(I-XB)^{-1}\), and \(Y=(I-XB)^{-1}X\). Let \(R_e=2|e-k|/3,\ T_e=2|e-k-3|/3\). All edges between the local block and the exterior are unchanged; the incidence vector from its site \(i\) is \((3-i)R+iT\).

Define \(x=R^TYR,\ y=R^TYT,\ z=T^TYT,\ \delta=xz-y^2\). The first three series are coefficientwise nonnegative. In squarefree exterior variables \(\delta=4(Z-1)/9\) is also coefficientwise nonnegative. Indeed if \(w_e=|e-k-3/2|,\ v_e=\operatorname{sgn}(e-k-3/2)\), then \(R=(2/3)w+v,\ T=(2/3)w-v\). The skew matrix \(2(wv^T-vw^T)\) makes \(B+2(wv^T-vw^T)\) strictly triangular after ordering the two sides separately. The rank-two determinant lemma gives \(1+4\det([w,v]^TY[w,v])=Z\), and the change of basis gives the displayed formula for \(\delta\).

Add
\[
       (3-i)(3-j)x+((3-i)j+i(3-j))y+ijz
\]
to each local entry \(ij\). Decomposing a matching into exterior cycles and traversals between the four local sites shows that the gain of the scaled permanent is \([x_E]Z\) times the difference between these two effective four-by-four permanents, with multiplication before extraction. In the basis obtained by replacing \(xz\) with \(y^2+\delta\), the local difference is
\[
     345+384x+888y+204z+360xy+900y^2+360yz+288\delta+648x\delta .
\]
This polynomial identity follows by summing the 24 permutations, independently reproduced in the verifier. Consequently the desired gain is positive when \(E\) is empty or has at least two sites, since the constant term \(345\) then contributes \(345\operatorname{per}(B)>0\). For a singleton exterior \(R_e,T_e>0\) give a positive linear coefficient.

The same argument applies to any nonnegative exterior for which \(\delta\) is coefficientwise nonnegative. For example the compression criterion in the companion negative-type note applies. Other corrections intersecting the four-site block can change its exterior incidences and require separate treatment.

## A full left-to-right sweep

For an initial interval of \(m\) sites, take scaled local \(2D+\sum_{j=0}^{m-4}L_j\), and add \(L_{m-3}\). Every exterior site lies to its right. Write \(d_i=m-1-i\); its exterior incidence is \(R+d_i T\), where \(R_e=2(e-m+1)\), \(T_e=2\). With \(x,y,z,\delta\) defined from these vectors as before, \(\delta=4(Z-1)\): their skew wedge has entries \(4(e-f)\), twice the skew matrix which triangularizes \(B\). Comparing the local permanents with the entry \(x+(d_i+d_j)y+d_i d_j z\) added gives the exact gain at that step, for any larger total order. The verifier expands the polynomials and checks that every coefficient in \(x,y,z,\delta\) is nonnegative at \(3\le m\le13\). Thus these initial sweep steps are valid inside arbitrary larger natural intervals. The all-orders sweep would require a uniform argument in \(m\).
