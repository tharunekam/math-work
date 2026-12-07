# Polarized exact sixth moment with six independent roles

For finite supports in an ordinary \(B_3\) set, let \(S_f(t)=\sum_n f(n)e(nt)\) and \(\langle f,g\rangle=\sum_n f(n)\overline{g(n)}\). Let \(F_i=\prod_{k\ne i} f_k\) and \(G_j=\prod_{k\ne j}g_k\). The exact polarized moment is
\[
 \int_0^1 \prod_{i=1}^3 S_{f_i}(t)\,
                 \overline{\prod_{j=1}^3 S_{g_j}(t)}\,dt
 =\sum_{\pi\in S_3}\prod_i\langle f_i,g_{\pi(i)}\rangle
 -\sum_{i,j=1}^3 \langle f_i,g_j\rangle\langle F_i,G_j\rangle
 +4\,\langle f_1f_2f_3,g_1g_2g_3\rangle .
\]
All six coefficient arrays can be different and complex. With indicators of six arbitrary role sets this gives the exact integer collision count between two potentially different Cartesian products. For a common negative sign in role \(i\), interchange \(f_i\) with \(\overline{g_i}\) and \(g_i\) with \(\overline{f_i}\) before applying the formula. For indicators this just interchanges the two sets. A common affine rounding preserving \(B_3\) gives the same identity after relabeling sites. At a modulus greater than all possible absolute differences between the two products' sums, the modular mixed count agrees with the expression.

To see the coefficients, fix ordered triples \(x,y\) and count the even and odd permutations carrying \(x\) to \(y\), denoting these counts \(e,o\). With a true \(B_3\) support,
\[
 \mathbf1_{\sum x=\sum y}+ e o
       =e+o+4\mathbf1_{x_1=x_2=x_3=y_1=y_2=y_3}.
\]
Indeed, the number of admissible permutations is zero, one, two or six. A two-permutation fiber contains one permutation of each parity. All six occur exactly for one repeated site on both sides. Summing \(e+o\) against the product weights gives the permanent. In \(eo\) there are nine pairs, one for each \((i,j)\): an even and an odd permutation always agree at exactly one role \(i\mapsto j\). Both images match precisely when those two sites agree and the other four sites form a second common class, which may coincide with the first. Its contribution is therefore \(\langle f_i,g_j\rangle\langle F_i,G_j\rangle\). The last term is the sixfold coincidence.

The pure Lean module proves this **pointwise** identity for all six sites in a true B₃ row. It uses the worker’s list-permutation definition with repeats and checks the orbit indicator against actual integer sum equality. The finite summation and complex integral above are the paper argument. The native check separately exhausts 262,144 ordered choices of six independent role sets on the three-site base and all eight sign vectors. [Lean source](finite-packing/TripleOrbitB3.lean) · [Kernel and native receipts](receipts/polarized-role-counts.json) · [Native verifier](verify_six_role_polarization.cjs)
