# Independent audit of the finite quotient enumeration

The registered declaration asks for a weak peak for every integer \(n\ge2\). The saved finite calculation gives a weak peak for each of 261 distinct moduli, namely \(2,\ldots,256\) and \(343,512,625,729,945,1024\). I checked each sphere against an independently chosen peak test and rederived the quotient state encoding and transitions below. The six additional large moduli and \(201,\ldots,256\) rely on quotient traversal and the exact lift formula. No full-matrix traversal at those moduli is claimed. The registered declaration still contains its original placeholder. This audit supplies finite and mathematical evidence only.

## State encoding and transitions

Write a matrix as two columns \(x=(a,c)\), \(y=(b,d)\). A column is admissible exactly when \(\gcd(a,c,n)=1\), which holds exactly when there are \(u,v\) with \(ua+vc=1\bmod n\). For \(n>2\), an admissible column cannot coincide with its opposite, since \(2x=0\) would give \(2(ua+vc)=0\). Keeping the lexicographically smaller of \(x,-x\) therefore picks one sign for each matrix modulo \(\{I,-I\}\), even when the ring has further scalar square roots of one.

For a chosen column, set \(y_0=(-v,u)\). The matrix with columns \(x,y_0\) has determinant one, so these columns form a basis over \(\mathbf Z/n\). For an arbitrary second column \(y\) satisfying \(\det(x,y)=1\), its \(y_0\)-coordinate in this basis is one and its \(x\)-coordinate is \(ub+vd\). This proves existence and uniqueness of the code \((x,t)\) with \(y=y_0+t x\), including composite moduli.

Right multiplication by \(T^{\pm1}\) gives \((x,y\pm x)\), so \(t\) changes by \(\pm1\bmod n\). Right multiplication by \(S\) gives \((y,-x)\). If \(x'=\sigma y\) is the representative of the new column, the new second column is \(-\sigma x\), hence its coordinate is \(-\sigma(u'a+v'c)\). The two branches in the source implement exactly this residue. The inverse rotation gives the same quotient edge. The representatives of the first columns \((1,0)\) and \((0,1)\) have positive signs for \(n>2\). These ranks describe \(\{t^k\}\) and \(\{st^k\}\), respectively. The identity has second column \((0,1)\) and coordinate \(v\).

All codes fit in the chosen types on \(3\le n\le1024\). There are at most \(n^2/2\) first-column ranks and at most \(n^3/2\le2^{29}\) quotient states. The products and two-term dot products involving modular entries are below \(2n^2\). The two successive Bezout calculations combine coefficients of inputs at most \(n\), so even the unreduced coefficient products fit in a signed 32-bit integer. No right action omits a possibility available in the symmetric generating set.

## Sphere reconstruction

Nontranslation classes have a quotient geodesic containing \(s\). Switching its lift at that occurrence between \(S\) and \(S^{-1}=-S\) realizes each sign at the projected distance. The same holds for a translation class with such a geodesic. Every other projected geodesic for \(t^k\) is pure translation and lifts to \(T^k\). Thus \(T^k\) is always a lift at projected distance. Also \(d_G(-T^k)=1+d_Q(st^k)\). For the upper bound choose the sign of a leading rotation after lifting a shortest spelling of \(st^k\). For the lower bound, cyclically move the translation prefix before the first rotation in a shortest spelling of \(-T^k\) to its end. That prefix commutes with the whole product. Deleting the first rotation after projection gives a spelling of \(st^k\).

If \(h_d,t_d,r_d\) count the quotient sphere, its translation elements, and its rotated-translation elements respectively, then \(g_d=2h_d-t_d+r_{d-1}\), with \(r_{-1}=0\). The C++ accumulation preserves the possible last layer of index one greater than the quotient diameter and drops it only when empty. The three traversal bitmaps track all seen entries, the current distance and the next distance. An entry is marked seen when first queued. Bits of the old current layer are cleared during expansion, so after swapping, the new destination bitmap starts empty. This is ordinary breadth-first distance enumeration.

## Independent data checks

The replay script [verify.py](verify.py) reads the saved rows without running the original enumerator. It checks all seven source, binary, runner, baseline and result digests bound by the quotient receipt, and the original full-group source digest from its exploration receipt. A fresh build with the documented flags and Debian GCC 14.2.0 produced the same executable SHA-256, \(\mathtt{a8a66de5ad926992f34ecc4019a0f5d85e6bf338447255ba93ab6ca222f00f44}\). The review also confirmed the following coverage by reading actual modulus indices in order and detecting duplicates.

| Saved rows | Exact indices | Independent checks |
|---|---|---|
| Full-group baseline | 2–43 and 44–200 | 199 arrays, independently computed cardinalities and weak peaks. For 2–43 the earlier Python arrays also agree element by element. |
| Quotient crosscheck | 3–200 | 198 complete reconstructions equal the full-group baselines element by element. |
| Quotient extensions | 201–256 and the six listed larger moduli | 62 complete arrays verified against the signed-fiber reconstruction, independently computed cardinalities and weak peaks. |

For each modulus I independently counted first columns by summing over \(a\bmod n\). With \(u=\gcd(a,n)\), exactly \((n/u)\varphi(u)\) choices of \(c\) are coprime to \(u\). Multiplication by the \(n\) completions of each column gives the group order without using the software's prime-product formula. All records have positive entries through their indicated diameter and the correct group order. Choosing the *first global maximizer* as peak and separately sorting/comparing its prefix and suffix verifies the exact weak inequalities, including flat segments. All target spheres beyond the diameter are zero. At \(n=2\) the full-group array is \(1,2,2,1\), and the sign quotient is excluded.

For 28 small moduli (3–25, 29, 33, 53, 54 and 65), the audit additionally computed labeled distances using raw four-entry matrices. For each individual sign pair it obtained quotient distances by taking the smaller full-group distance. The resulting whole quotient arrays and both recorded fiber histograms agreed bin for bin. For each exponent, the identity for the negative lift held separately. This check covers cases with delay one, a zero-delay suffix and both types of antipodal behavior. No large BFS was repeated. The checked output is [check-results.json](check-results.json).

At \(n=1024\) the checked order is \(805306368\), the earliest peak has index 38 and contains \(134917684\) elements, and the diameter is 50. Taken together, the files establish a finite observation. They leave all other moduli and the universal Lean declaration unresolved.
