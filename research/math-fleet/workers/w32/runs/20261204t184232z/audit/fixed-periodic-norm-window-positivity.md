# Actual palette positivity for fixed periodic residue masks in quadratic norm windows

Status: ordinary corollary of the independently reviewed fixed-field norm/orientation theorem in blob767075411ce27ede55cce1b0cf0453c77eb9b807. No Lean verification, no upstream submission, and no exact ray-class coefficient claim. This extends fixed-period multiplier transfer to quadratic extensions with at least one physical complex place, including both CM and mixed signature.

## 1. Fixed data and conclusion

Fix a quadratic K/F, F totally real of degree d, with at least one complexified physical place, and use Minkowski notation \(\mathcal Q,V_K,\Omega\) and signed norm-element density \(L_{K/F}>0\) from the companion. Fix a nonzero ideal I of O_K and nonempty sets of residues \(S_A,S_B\subset O_K/I\). Let U,V be fixed bounded nonempty open subsets of V_K. Define the periodic lattice masks
\[
 A_T=\{x\in O_K\cap TU:x\bmod I\in S_A\},\qquad
 B_T=\{y\in O_K\cap TV:y\bmod I\in S_B\}.
\]
Then for a constant \(c(K,I,S_A,S_B,U,V)>0\),
\[
 \liminf_{T\to\infty}
 \frac{|\Delta(A_T,B_T)|\sqrt{\log(T^{2d})}}{T^{2d}}
 \ge c(K,I,S_A,S_B,U,V)>0.
 \tag{1}
\]
The same holds after arbitrary deletions of a total of \(o(T^{2d})\) points.

If the windows are Jordan-measurable, the counts satisfy
\[
 |A_T|\sim \frac{|S_A|}{|O_K/I|}
 \frac{|U|T^{2d}}{\operatorname{covol} O_K}
\]
and the analogous formula for B_T. For disjoint configurations (for example disjoint U,V, or disjoint residue masks), if these two leading cardinalities agree, (1) thus gives an actual positive lower multiple of \(n/\sqrt{\log n}\) after exact balancing. Disjointness and equal density are not assumed tacitly.

## 2. Exact finite Euler modification for coprime norm elements

Choose an integer \(m\ge2\) with \(mO_K\subset I\), possible since I has finite index. Let \(\mathscr S_m\) be all base F-primes dividing \(mO_F\), and q=Np for each of these. The signed density for integral norm elements alpha with \((\alpha,mO_F)=1\) is
\[
 L_{K/F}^{(m)}
 =L_{K/F}
  \prod_{\substack{p\in\mathscr S_m\\p\ {\rm split\ or\ ramified}}}
       (1-1/q)
  \prod_{\substack{p\in\mathscr S_m\\p\ {\rm inert}}}
       (1-1/q^2).
 \tag{2}
\]
The rational primes are not the local indexing set here; use the individual primes of F above m.

Indeed, the ideal-norm indicator series has local factor \((1-q^{-s})^{-1}\) at a split or ramified F-prime, and \((1-q^{-2s})^{-1}\) at an inert F-prime (only even exponents occur). Requiring valuation zero deletes exactly those factors. Their inverses at s=1 give (2). The finite-class and signed-shape twists have the corresponding finite nonzero analytic Euler modifications; only the principal twist contributes the leading term, unchanged except for the factor in (2). The class/unit prefactor and the local shape Jacobian are unaffected. Integral saturation and orientation coupons may omit the finitely many primes over m and still have divergent eligible reciprocal sums. Equivalently their absolute exceptional-element bounds remain little-o after restriction to this positive-density subclass.

Consequently, in a fixed positive-volume compact Jordan region \(C\subset\Omega\), the coprime actual integral norms in \(S^2 C\) have count
\[
 (L_{K/F}^{(m)}|C|+o(1))\,
 \frac{S^{2d}}{\sqrt{\log(S^{2d})}}.
 \tag{3}
\]
Generic orientations from the companion are available for all but a little-o exception. If \(Nx=\alpha\) is coprime to \(mO_F\), then every such integral x is a unit modulo \(mO_K\): a K-prime above m dividing x would force the prime below to divide the ideal of its relative norm.

## 3. Uniform finite set of residue multipliers

Choose lifts a_0,b_0 in O_K of one residue in each mask, and put \(\delta=a_0-b_0\). This difference may be zero or a nonunit modulo m; neither is an exception to the argument.

Choose an interior pair \(\xi\in U,\ \eta\in V\) such that \(w_0=\xi-\eta\) has no zero coordinate in the archimedean field factors. This is possible because U-V is open and the coordinate hyperplanes have empty interior. Write \(\beta_0=\mathcal Q(w_0)\in\Omega\). Choose a small Euclidean neighborhood of w_0 such that all vectors there are differences of endpoints with a common positive margin inside U,V. In particular, after a slight further shrink, \(U\cap(V+w)\) contains a ball about \(\xi\) of a fixed radius for all these differences w.

Let \(G_m=(O_K/mO_K)^\times\). It is finite. The Minkowski lattice \(mO_K\) has a fixed finite covering radius \(\rho_m\), equally valid for all its cosets. Given a large fixed real number \(L>0\), for each \(r\in G_m\) choose
\[
 \gamma_r\in O_K,\qquad
 \gamma_r\equiv \delta r^{-1}\pmod{mO_K},\qquad
 \|\gamma_r-L{\bf1}\|\le \rho_m,
 \tag{4}
\]
where \({\bf1}\) is the embedded scalar 1 and the norm is the Minkowski Euclidean norm. Taking L sufficiently large makes all \(\gamma_r\) nonzero and every \(\gamma_r/L\) uniformly close to the scalar-one vector in every archimedean coordinate. Thus multiplication by any \(\gamma_r/L\) carries a suitably small neighborhood of w_0 into the chosen difference patch, regardless of which residue r is eventually encountered. This is the step that prevents a mismatch between the chosen orientation and the residue of its integral representative.

Fix a compact positive-volume Jordan box \(C\subset\Omega\) around \(\beta_0\), small enough to have a continuous local section of the norm map with values in that smaller neighborhood of w_0. These choices of m, C, L, and the representatives are now fixed and independent of T.

## 4. Norm-value transfer and its bounded multiplicity

Apply (3) at \(S=T/L\). By the companion orientation theorem, for every counted norm alpha except \(o(S^{2d}/\sqrt{\log S^{2d}})\), choose an integral x with \(Nx=\alpha\) and x/S sufficiently close to the section at \(\alpha/S^2\). This x has unit residue r modulo m. Set
\[
 z=x\gamma_r,\qquad \beta=Nz=\alpha N\gamma_r .
\]
Then
\[
 z\equiv\delta\pmod{mO_K},\qquad
 z/T=(x/S)(\gamma_r/L)
\]
lies in the desired actual interior difference patch, with its common margin. The multiplication is exact in K; it changes the norm by the fixed nonzero element \(N\gamma_r\).

The map from the selected alpha to beta has at most \(|G_m|\) preimages. For a fixed output beta and a fixed residue r, the input is forced to be
\[
 \alpha=\beta/(N\gamma_r).
\]
There is at most one such norm ELEMENT regardless of the number of x representing it. Summing over the finite possible r proves the claimed multiplicity bound. The representatives \(\gamma_r\) need not be units, and distinct r need not give different \(N\gamma_r\); these facts do not invalidate the upper bound.

## 5. Actual pairs in the specified cosets and robustness

For the chosen z, the set \(TU\cap(TV+z)\) contains a Euclidean ball of radius \(\rho T\) for a fixed \(\rho>0\). It therefore contains \(\gg_{K,m,U,V}T^{2d}\) points p in the coset \(a_0+mO_K\). Put q=p-z. Then
\[
 p\in TU,\ p\equiv a_0\pmod{mO_K},\qquad
 q\in TV,\ q\equiv b_0\pmod{mO_K}.
\]
Because \(mO_K\subset I\), these are points of the two requested periodic masks. Each pair has cross squared norm beta. For fixed z these pairs form a matching, so arbitrary total deletion of \(o(T^{2d})\) points cannot remove this beta. The physical embedding of F is injective; distinct beta give distinct squared Euclidean distances and therefore distinct Euclidean distances.

Combining the estimates gives an explicit positive admissible constant in (1):
\[
 c=\frac{L_{K/F}^{(m)}|C|}{|G_m|\,L^{2d}}.
 \tag{5}
\]
Indeed \(\log((T/L)^{2d})/\log(T^{2d})\to1\) for the fixed L. No optimization of (5) or claim that it is the exact periodic leading coefficient is made.

## 6. Limits

The field, ideal/modulus, residue masks, continuous windows, and all angular/endpoint tolerances are fixed before T tends to infinity. An increasing modulus can make both \(|G_m|\) and the needed L large, invalidating any putative uniform positive constant. This corollary does not establish a ray-class equidistribution formula for individual norm residues and does not constrain arbitrary sparse arithmetic subsets of a given coset.

The primary fixed-field analytic inputs, including Frączyk–Szumowicz §7.2 Lemma 7.2 for principal prime generator orientations and Coleman for norm ideal/element counting, are cited and specialized explicitly in the companion:
https://arxiv.org/pdf/1810.11110
https://eprints.maths.manchester.ac.uk/297/1/HooleyHuxleyII.pdf
https://eprints.maths.manchester.ac.uk/299/1/HooleyHuxleyIII.pdf
