# Integer rounding of cubic Bose–Chowla representatives

Let \(A_q\subset[0,M-1]\), \(M=q^3-1\), be the canonical integer representatives of a cubic Bose–Chowla set. Fix an integer map \(F\) satisfying \(F(n+D)=F(n)+K\) for fixed integers \(0<K<D\). For any \(U_q\subset A_q\) whose rounded image is an integer \(B_3\) set,
\[
 \limsup_{q\to\infty}\frac{|F(U_q)|^3}{(K/D)M}\le\Lambda_F<1 .
\]
The rounded values lie in an interval of length \((K/D)M+O_F(1)\). The same bound holds if the only forbidden collisions are equal rounded triple sums on six distinct images. Consequently the full rounded family has \(\Omega_F(q)\) pairwise disjoint six-label violations. Deleting \(o(q)\) old labels cannot restore \(B_3\).

For the fixed rational slope \(Q/P\) in lowest terms and \(F(n)=\lfloor Qn/P+\beta\rfloor\), one may take
\[
 \Lambda_F=\min\left\{\frac13+\frac{2}{3Q},\
 \max\left[\left(1+\frac{1}{2(P-1)}\right)^{-2},
            \left(1+\frac{P-1}{4P}\right)^{-1}\right]\right\}.
\]
This includes nearest rounding with a fixed upward tie rule. On rational inputs a fixed downward tie rule is represented by a sufficiently small downward offset. Nearest rounding with ties to even has period \(2P\) and drift \(2Q\), covered by the general bound.

## Fixed shifts in the splitting ensemble

Write \(a(x)=\log_g(\theta-x)\in[0,M-1]\) for \(x\in\mathbb F_q\), with \(g\) a generator of \(\mathbb F_{q^3}^\times\) and \(\theta\) of degree three. Choose \(d\) distinct fixed integer shifts \(j\). Consider all tuples of \(d\) ordered three-label rows whose sums of full logs differ modulo \(M\) by the designated shifts. Any row \(j_0\) may serve as source. Give its three labels arbitrary test functions of absolute value at most one. On the first two labels of each other row test arbitrary cyclic characters, leaving its third label unweighted. After division by \(q^3\), the weighted total equals the product of the three source empirical means plus \(O_d(q^{-1/4})\) if all the response characters are principal. If some response character is nonprincipal, the whole total is \(O_d(q^{-1/4})\), uniformly in the character orders.

This is the fixed-list version of W34's geometric splitting estimate. The multipliers \(g^{j-j_0}\) can have growing order, so one needs the list argument in its proof. The response to a monic split input cubic \(f\) is the unique monic cubic \(f_\kappa\) with \(f_\kappa(\theta)=\kappa f(\theta)\). For two fixed input roots \(r,s\), let \(P=(X-r)(X-s)\) and let \(L_\kappa(P)\) be the quadratic representative of \(\kappa P(\theta)\), with top coefficient \(c_\kappa\). With third root \(z\) and minimal polynomial \(m\), the response pencil is
\[
 (X-z)L_\kappa(P)+(1-c_\kappa)m(X).
\]
Apply the private-branch calculation to the displayed list of distinct nonidentity multipliers for \(s\) and again for an independent \(s'\). In odd characteristic the double-root conics separate nonproportional multipliers; the escaping-branch coefficient separates proportional ones. In characteristic two the secondary branch for each nonscalar \(\kappa\) uses the reference \(\kappa/(\theta+m_2)\), with \(m_2\) the quadratic coefficient of \(m\). Both calculations exclude \(O_d(q^2)\) triples \(r,s,s'\). They use distinctness of the listed factors, with polynomial degrees bounded by their number, regardless of multiplicative closure or orders. The geometric group on the doubled cover is \(S_3^{\,2(d-1)}\).

For a nonprincipal tested character, the independent permutations above \(z=\theta\) can assign the special root to that slot and to the untested third slot in every other factor. The tame tensor character is geometrically nontrivial and has complete sum \(O_d(\sqrt q)\). The unweighted cover has \(q+O_d(\sqrt q)\) points on the corresponding open curve. These bounds are uniform in the character orders. Centering the principal splitting counts and applying the doubled Cauchy–Schwarz estimate gives the claimed \(O_d(q^{-1/4})\) against bounded input weights. Reanchoring uses the ratios of the same multipliers to the new source. The cited manuscripts supply the private-branch, genus and character estimates. Their quotient conclusions concern modular reduction; the application here rounds the integer representatives. [Odd-characteristic splitting proof](../../w34/runs/20261204-erdos241/RESEARCH_BOSE_ALL_FIXED_QUOTIENTS.md) · [Characteristic-two splitting proof](../../w34/runs/20261204-erdos241/RESEARCH_BOSE_SIMULTANEOUS_CHAR_TWO.md)

## Residue and height tests

For a fixed interval \(I\subset[0,1]\) and \(r\bmod D\), the old integer sites \(n/M\in I,\ n\equiv r\bmod D\) form a truncated arithmetic progression. Its normalized cyclic Fourier coefficients have absolute sum \(O(\log M)\). Indeed a progression of length \(L\) contributes at most \(M^{-1}\min(L,1/(2\|kD/M\|))\) at frequency \(k\), with the second term infinite at zero. The grid has \(M/\gcd(M,D)\) distinct frequencies repeated \(\gcd(M,D)\) times, and \(L\le M/\gcd(M,D)+1\). Summing the harmonic bound proves the estimate. Its principal coefficient tends to \(|I|/D\); completing against Katz's \(2\sqrt q\) line-character estimate gives the same limiting fraction on \(A_q\).

On a subsequence the retained measures in the old residue \(r\), normalized by \(q\), converge to \(p_r(u)\,du/D\) with \(0\le p_r\le1\), by domination by the uniform unmarked limit. Expanding the two free response indicators in every row multiplies the splitting error by at most \(O_d((\log M)^{2(d-1)})\). In the limit the three source coordinates therefore follow their product empirical laws, colored kept when requested. Each of the other \(2(d-1)\) free coordinates has independent uniform height and residue. Rectangle tests determine this law. The last height in a response is given modulo one by the source sum plus its shift divided by \(M\), less its two free heights. The boundaries for all the resulting interval cuts are null.

## Local packing of coincident rounded sums

In \(G=\mathbb Z^2/\mathbb Z(D,K)\) put \(R=\{[(r,F(r))]:0\le r<D\}\). For a fixed output value \(Y\in\{0,\ldots,K-1\}\), every element of \(3R\) with output congruent to \(Y\) has a unique representative \((S,Y)\). For each such \(S\) choose a representing triple of residues, independently across rows. Form the splitting ensemble with shifts \(S-S_0\), where \(S_0\) designates one row. The shifts are distinct modulo \(M\) for sufficiently large \(q\).

At a common interior Lebesgue point \(u\) of the densities, restrict all old heights to the interval \(J\) of width \(h<1/3\) centered at \(u\), contained in \((0,1)\), and require the chosen old residues. The old row sums differ by exactly \(S-S_0\) as integers: their differences have magnitude at most \(3hM\) and their prescribed shifts are bounded. The last residue in every response follows from the three source and two free response residues because the prescribed residues in row \(S\) sum to \(S\bmod D\). If the original total of row \(S_0\) is \(S_0+Dn\), the original total of row \(S\) is \(S+Dn\). The definition of its graph class makes its rounded sum \(Y+Kn\). Every row therefore has the same rounded sum.

The limiting uncolored mass of this event for fixed \(h\) is \(D^{-(2d+1)}V_d h^{2d+1}\) with \(V_d>0\) independent of the digits, center and anchor. In the \(2d+1\) free height coordinates all remaining coordinates are ordinary affine combinations on the event. Translating the common center and scaling by \(h\) gives a fixed region containing a neighborhood of the all-midpoint configuration. Reanchoring is an integer linear change of free variables with integer inverse after accounting for the shifts, which vanish upon division by \(M\). Coincident old heights are proper hyperplanes of measure zero. Equal rounded labels also have zero limiting mass there because \(F(n)=(K/D)n+O_F(1)\). The case of a single row is included.

To compute the mass with a specific row kept, use that row as source and insert its three retained densities. After division by the uncolored mass and passage to \(h\downarrow0\), its survival probability tends to the product of its three \(p_r(u)\)'s. Replacing one density by its Lebesgue-point value costs \(O_d(h^{2d}\int_J|p_r(v)-p_r(u)|\,dv)=o(h^{2d+1})\). At most one row may be fully retained on a set with no collision on six distinct images, except for the null coincidences. Optimize the three digits for each possible \(S\) separately and sum over \(Y\). This gives
\[
 \sum_{z\in3R} H(z)\le K,\qquad
 H(z)=\max_{\substack{x_i=[(r_i,F(r_i))]\in R\\ x_1+x_2+x_3=z}}
                 p_{r_1}(u)p_{r_2}(u)p_{r_3}(u).
\]
There are only finitely many residue choices.

## Strict coefficient and matching bounds

Write \(p=D^{-1}\sum p_r(u)\), \(p_*=\max p_r(u)\), \(p_0=\min p_r(u)\), and \(T=|3R|\). Fix the first two graph elements at a maximizer and allow the third to vary. These give \(D\) distinct sums, so
\[
 K\ge Dp_*^2p+(T-D)p_0^3.
\]
In fact \(T>D\). Equality would imply every \(a+b+R\), \(a,b\in R\), equals \(3R\). All differences in \(R-R\) would stabilize \(R\), putting \(R\) in a coset of its finite stabilizer. Yet the torsion of \(G\) has size \(g=\gcd(D,K)<D\).

If \(p_*\ge(1+1/(2(D-1)))p\), the first term gives a strict factor over \(Dp^3\). Otherwise \(p_0\ge Dp-(D-1)p_*\ge p/2\). In either case
\[
 (D/K)p^3\le L_F=
 \max\{(1+1/(2(D-1)))^{-2},\ (1+(T-D)/(8D))^{-1}\}<1 .
\]
There is a second bound approaching one third when \(K/g\) grows. For finite nonempty \(B,C\subset G\) take \(b\in B\) of least projected coordinate in \(G/G_{\rm tors}\cong\mathbb Z\), and \(c\in C\) of greatest projected coordinate. The sets \(b+C\) and \(B+c\) overlap only in the fiber over \(b+c\), of size at most \(g\). Thus \(|B+C|\ge |B|+|C|-g\). For \(T_z=\{[(r,F(r))]\in R:p_r(u)\ge z\}\) and \(0<z\le p_*\), each point in \(3T_z\) has \(H\ge z^3\) and \(|3T_z|\ge3|T_z|-2g\). Integration against \(3z^2\,dz\) gives
\[
 K\ge 3\sum_r p_r(u)^3-2g p_*^3\ge 3D p^3-2g.
\]
Take \(\Lambda_F=\min(L_F,1/3+2g/(3K))\). For the reduced rational floor, \(D=P,\ K=Q\), and \([(r,F(r))]\mapsto Qr-PF(r)\) is an isomorphism \(G\cong\mathbb Z\). The errors are \(P\) consecutive integers, so \(T=3P-2\). This gives the bound displayed at the beginning.

Integration gives retained old-label fraction at most \(((K/D)\Lambda_F)^{1/3}+o(1)\). On a rounded subinterval of fixed relative width \(w>0\) the corresponding cubic coefficient is at most \(\Lambda_F w^2\), by applying the local density bound on its old macroscopic preimage. In the full family form the hypergraph of collisions on six distinct old labels with six distinct images. The complement of the vertices of any maximal matching contains no edge. Hence the matching has size at least \((1-((K/D)\Lambda_F)^{1/3}-o(1))q/6\). To ensure rounded-image disjointness across edges, first remove all preimages in duplicated image fibers. Any equal images force a positive old difference bounded in terms of \(F\), and \(B_2\) allows each positive difference at most once, so this costs \(O_F(1)\) labels.

## Direct two-row count and finite check

Choose \(t,t+b\), with \(b\ne0\), such that \(F(t+b)=F(t)\). Such integers exist since \(D>K\): two residues have congruent output modulo \(K\), and a shift by a multiple of \(D\) aligns their outputs. For floor rounding one may take \(b=1\). Take two rows with original sum shift \(b\), all six heights in a fixed interior interval of width \(h<1/3\), and the three source and first two response residues all equal to \(t\bmod D\). The final residue is \(t+b\bmod D\). Both rounded sums agree by periodicity. The ordered six-distinct-image count is
\[
 \left(\frac{11h^5}{20D^5}+o(1)\right)q^3 .
\]
Here the local volume is the central density of six unit uniforms, \((3^5-6\cdot2^5+15)/5!=11/20\). Each old mark meets at most \(36q^2\) tuples: fix its slot, choose the other two labels on its side, and apply cyclic \(B_3\) for the opposite triple up to its six orders.

Run [verify_bose_rounding.py](../turnpike/verify_bose_rounding.py) with the following command from the worker directory.

~~~sh
python turnpike/verify_bose_rounding.py
~~~

At \(q=61\), slope \(2/3\) and floor rounding, the program counts 1,277 unordered collisions on six distinct images, including 986 with original totals one apart, and greedily selects eight with disjoint old-label supports. For nearest rounding the counts are 1,199, 983 and eight. At slope \(10/11\) the corresponding floor counts are 780, 711 and six, and the nearest counts are 724, 676 and seven. These calculations concern the stated representatives. The general proof uses the finite-field estimates above and leaves the upper bound for arbitrary interval \(B_3\) sets open.
