# Strict sparse halves with arbitrary weights on the matching pairs

On the dense nine-vertex template 2037, keep all four hub-neighbor capacities equal to \(a\). The hub capacity \(h\) and all four matching-vertex capacities are unrestricted. Then the minimum unordered half energy is strictly less than \(1/50\), with exactly two boundary exceptions. In those exceptions \(h=1/5\), all four neighbors have capacity \(1/10\), one matching pair has capacities \((1/5,1/5)\), and the other pair has capacities \((0,0)\). Each exceptional weighting has minimum exactly \(1/50\). On the thinner template 2041 the maximum is strictly below \(1/50\) across this entire compact stratum.

## The three-dimensional original certificate

Use the literal original physical order and the hub, neighbor grid \(N_{ij}\), and pairs \(P=(P_0,P_1), Q=(Q_0,Q_1)\) recorded in `Nine-grid-alignment.md`. First replace the capacities within each matching pair by their respective means \(p,q\). By interchanging the two pairs assume \(p\ge q\), and put \(u=p-q\). The whole parameter domain is the tetrahedron
\[
 h,a,u,q\ge0,\qquad h+4a+2u+4q=1.
\]
In homogeneous integer coordinates write \(D=h+4a+2u+4q\) and divide each coordinate by \(D\). Its four axis vertices are \(H,A,U,V\). The unique possible equality point is \(C=(2,1,2,0)/10\), inside the face \(HAU\). Split that triangle at \(C\) and cone its three parts to \(V\). The starting tetrahedra are \(CHAV,CAUV,CUHV\).

The certificate has 131 further edge bisections and 134 terminal tetrahedra. At each bisection, replacing either endpoint of the specified edge by its midpoint gives the two closed child simplices, whose union is their parent. At every terminal cell each corner has an explicit nine-coordinate original selector \(X_i/(2D_i)\), where \(D_i\) is the denominator of the corresponding capacity. All four selectors meet their original box and half-mass constraints. For every ordered pair of corners, write \(B(X_i,X_j)=\sum_{\{v,w\}\in E}(X_{iv}X_{jw}+X_{iw}X_{jv})\). The literal exact comparisons are
\[
 25B(X_i,X_j)\le4D_iD_j .
\]
Their right scale gives an unordered polarized energy of at most \(1/50\). The diagonal comparison is strict at every corner other than \(C\). For any point in a terminal tetrahedron take the same barycentric combination of its four selectors. This is an original half, and its unordered energy is the sum of the pair controls with nonnegative coefficients \(\lambda_i\lambda_j\). Every point other than \(C\) puts positive weight on a strict diagonal.

The independent readback checks 59 distinct rational weights, 4,824 original box entries, 536 exact half masses and all 2,144 ordered coefficients on the original 14 edges. The 526 noncentral diagonals are strict. The remaining ten diagonal appearances refer to the same balanced boundary point. The greatest rational denominator is 1,280 and the maximum subdivision depth is 14.

## Returning to the unequal original pair capacities

Hold fixed a selected total \(s\) on a pair. Let its actual capacities be \(c_0,c_1\), of average \(p\), and suppose the donor selected \(z_0,z_1\le p\) with \(z_0+z_1=s\). Put \(\min(\max(c_0,c_1),s)\) at the larger-capacity vertex and the residual at the other vertex. The new larger selection is at least \(\max(z_0,z_1)\), the residual fits, and the selected matching-edge product weakly decreases. For a fixed selected neighbor table the two prices of the \(P\) vertices are its two row sums. Swap the rows, if needed, to put the larger new \(P\)-selection opposite the smaller price. The resulting \(P\)-to-neighbor contribution is no larger than its donor value, by the two-term rearrangement inequality and the increased concentration at fixed total. Independently swap the neighbor columns for \(Q\). Uniform capacities on \(N\) preserve the entire box after these permutations. The hub contribution is unchanged and the graph has no \(P\)-to-\(Q\) edges. This works with zero capacities too.

If the averaged capacity is the exceptional point \(C\), only one of the two matching pairs is occupied. Select the hub to \(1/5\), choose zero on \(N\), and distribute \(3/10\) on this pair with maximum concentration. Its product is strictly below \(1/50\) when its larger capacity exceeds \(1/5\). If both are \(1/5\), the physical support is a balanced five-cycle after grouping the two neighbors in each appropriate row or column. The five class masses are all \(1/5\). The quotient energy identity, or the elementary balanced pentagon endpoint minimum, gives exactly \(1/50\).

On 2041 the two potential exceptional weights have an independent half of cost zero. In the local vertex order \(0,\ldots,8\), supporting these halves on \(\{1,2,3\}\) or \(\{1,2,6\}\) gives weights \(1/5,1/10,1/5\) respectively. Compactness and continuity give a uniform strict gap on that graph's closed stratum.

## Reproduction

`nine-pair-mean-tree.json` contains the entire partition and the original selected coordinates at all four corners of every terminal tetrahedron. Run `node verify_nine_pair_means.mjs` to replay all topology and physical constraints against the content-bound original Vega graph. The verifier additionally constructs 670 nonsymmetric original halves at strictly interior barycentric weights and checks their capacities, physical energy and concentration ordering using integers. The accompanying JSON gives its exact counts and the SHA-256 of the tree. The finite certificate applies directly to the original nine-vertex physical graph. A shortcut through only the vertices of a more restrictive five-cycle polytope gives \(2052/102400>1/50\) at \((h,a,p+q)=(52,31,72)/320\) and is unnecessary here.
