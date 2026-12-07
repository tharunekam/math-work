# Three active opposite rows and their doubleton signatures

Use the strictly violating minimum and generic perturbation from GENERIC_ACTIVE_REDUCTION.md, normalized to threshold one and coefficient eight. Fix a part A such that the opposite part B has exactly three strictly active vertices along the generic subsequence. Let \(T_i\) be the nonempty three-bit predecessor signature of each A atom. These signatures are distinct, so A has at most seven atoms. Suppose the singleton signatures and all three doubleton signatures occur. The mass of A at the unperturbed limiting minimum then satisfies
\[
 A\le2+\tfrac34 Z_A-\tfrac12 Z_B\le2+\tfrac12 Z_A<13/6.
\tag{1}
\]
Here \(Z_A=\sum_{i\in A}p_i(1-U_i)_+\) and similarly for B. This conclusion does not require exactly three strict active vertices in A. In particular it excludes A as a part of mass above \(11/5\).

## Forced selected paths

For two different singleton atoms i,j, let k be their union-signature doubleton. The direction \(h=e_i+e_j-e_k\) keeps all three opposite active outgoing masses fixed, since its signature vector is zero. At each wall-free perturbed minimum the Hessian is positive definite in all nonzero directions. Deficits on A are linear in the A weights, and the remaining B rows are strictly above the wall. The only quadratic term in this direction is the selected same-side-pair form
\[
 M_{ij}-M_{ik}-M_{jk}>0.
\]
Every \(M_{uv}\) is the sum of the weights of selected opposite middle vertices between u and v, so \(M_{ij}>0\) forces at least one selected AAB path with endpoints i,j. Choices of graph and cover were fixed before perturbation. At the limit the coordinates remain positive and its unperturbed stationarity holds. In particular, for the middle vertex b of this path,
\[
 p_i p_j\le\widehat m_b=(6I_b-3r_b^2)/8
       \le3Z_A/4,\qquad I_b=\sum_{w\to b}p_w r_w .
\]
This holds for each of the three singleton pairs.

## Three products and mass

Let \(x\ge y\ge z\ge0\), \(x\le1\), with all products of distinct weights at most \(k\le1/4\). If \(x\le2k\) then \(x+y+z\le6k\le1+2k\). Otherwise \(x(y+z)\le2k\), and \((x-1)(x-2k)\le0\) gives \(x^2+2k\le x(1+2k)\). Since \(x>0\), the same sum bound follows. Thus the total singleton weight \(S_1\le1+2k\) for \(k=3Z_A/4\), as \(Z_A\le2(Z_A+Z_B)/3<1/3\).

Write \(p_{123}=0\) when the tripleton is absent. In the limit the three marked outgoing masses are at most one and all other B outgoing masses are at least one. Incidence counting gives
\[
 3-\sum_{b\ {\rm marked}}r_b
   =\sum_{i\in A}|T_i|p_i=2A-S_1+p_{123}.
\]
All B weights are at most one; hence \(Z_B\le\sum_{b\ {\rm marked}}r_b\). This proves \(2A-3+Z_B\le S_1\le1+(3/2)Z_A\). The stationary face balances give \(Z_B\ge Z_A/2\), which establishes (1).

## Exact remaining roster

Given the preceding 755-orientation roster, delete a high-side choice if that side contains all three doubletons. The three core counts are now \(32,0,14\), or 46 in total. All remaining high sides have three singletons, exactly two doubletons, and a tripleton. Their opposite sides have all seven signatures. The terminal six-active family and larger active counts remain open.

Run node verify_active_doubletons.mjs with six-active-variance-residual.tsv (Git blob eb5df5a7c0e1a38c9eb389759e6a9f53c44acc11) and this packet's six-active-doubleton-residual.tsv. The verifier reconstructs both incidence arrays, checks every high-side singleton, applies the doubleton test and compares every output record byte for byte.
