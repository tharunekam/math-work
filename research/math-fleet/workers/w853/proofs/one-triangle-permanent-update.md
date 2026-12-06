# Exact nonlinear change on one consecutive triangle

Start with \(D_{ij}=|i-j|\), fix \(a,b=a+1,c=a+2\), and form \(L_i\) supported on these three sites. Its entries in both orientations of \(ab\) and \(bc\) are \(+1\), those of \(ac\) are \(-2\), and all other entries are zero. For exterior \(E\) and \(Z=\det(I-XD_E)^{-1}\) as in path-midpoint-cofactors.md,
\[
 \operatorname{per}(D+sL_i)-\operatorname{per}D
      =4s[x_E]\{Z^2-s(1+s)Z\}.
\]
Thus each isolated update of strength \(0\le s\le1/2\) is nondecreasing at every order. At \(s>0\) it is strict unless \(E\) is a singleton. Indeed \(Z\) has nonnegative coefficients and constant term one, so \([x_E]Z^2\ge[x_E]Z\). The latter is positive for \(|E|=0\) or \(|E|\ge2\), whereas both coefficients vanish for \(|E|=1\).

Eliminate the exterior to get its local three-by-three symmetric kernel \(K=D_{LL}+D_{LE}(I-XD_E)^{-1}XD_{EL}\), \(L=\{a,b,c\}\). The same path expansion gives \(\operatorname{per}(D+sL_i)=[x_E]Z\,\operatorname{per}(K+s L_i|_L)\). At natural distances,
\[
 K_{ab}=(K_{aa}+K_{ac})/2,\quad K_{bc}=(K_{cc}+K_{ac})/2,\quad
 K_{bb}=(K_{aa}+2K_{ac}+K_{cc})/4-1.
\]
These follow from the midpoint identity on exterior incident edges and the unit diagonal correction at the middle. The linear term in the three-site permanent expansion after extracting \(x_E\) is \(4[x_E]Z^2\), by the exact midpoint identity. The quadratic coefficient before extraction is
\[
 K_{aa}+4K_{bb}+K_{cc}+2(K_{ac}-2K_{ab}-2K_{bc})=-4.
\]
The two oriented triangles give cubic coefficient \(-4\). This proves the formula.

The full exchange of bands 1 and 2 equals half the sum of all these simultaneous triangle directions, plus half a unit in each orientation on the two boundary nearest-neighbor edges (counted with their multiplicity). Different triangles interact. The isolated polynomial does not claim positivity for their sum.
