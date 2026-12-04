# Orientation of integral relative-norm representations and actual cross palettes in fixed windows

Status: independently reviewed ordinary proof using fixed-field Hecke/prime-ideal inputs; not Lean-verified or an upstream submission. The result is for a fixed quadratic number-field extension and fixed regular windows as the common scale tends to infinity. No field-uniform conclusion is made.

## 1. Hypotheses and claims

Let F be totally real of degree d, and K/F quadratic with r>=1 complexified real places and s=d-r split real places. Fix a physical complex embedding. Let c denote the nontrivial automorphism of K/F. Write
\[
 V_K=K\otimes_{\mathbb Q}\mathbb R
       \simeq \mathbb C^r\times(\mathbb R^2)^s,\qquad
 V_F\simeq\mathbb R^d,
\]
and let \(\mathcal Q:V_K\to V_F\) be the relative norm: complex squared modulus at the first r places and real-coordinate product at the remaining s places. Let
\(\Omega=(\mathbb R_{>0})^r\times(\mathbb R^\times)^s\)
be its set of nonzero-coordinate allowable values. Lebesgue volume on V_F includes all split-place sign components.

The fixed-field integral norm density per unit signed volume is
\[
 L_{K/F}=
 \frac{2^{1-t}}{\sqrt{\Delta_F}\,\kappa_F\sqrt\pi}
 \sqrt{\kappa_K
 \prod_{\mathfrak p\,{\rm inert}}(1-N\mathfrak p^{-2})^{-1}
 \prod_{\mathfrak p\,{\rm ramified}}(1-N\mathfrak p^{-1})^{-1}},
 \tag{1}
\]
where t counts finite ramified primes and kappa is the Dedekind zeta residue. The ideal, class, unit, saturation and contour inputs are detailed in companion blobs 4c42d851ddabca22d55d121e3eb9ea3792044efa and 33b6757716660a9e5963d43daf499cdc5a55d7f4. Section 2 below supplies the individual sign-component refinement needed for arbitrary target regions.

**Orientation statement.** At any fixed prescribed accuracy, all but \(o(X/\sqrt{\log X})\) integral norm elements in a fixed bounded signed box of dilation \(X^{1/d}\) have integral representatives dense to that accuracy in their entire archimedean norm fiber modulo the norm-one units. Density is meant in the orientation quotient, defined in §3; the omitted bound counts elements, not only ideals.

**Actual-window lower bound.** Let U,V be bounded nonempty open subsets of V_K, and put
\[
 W=\mathcal Q(U-V)\cap\Omega.
\]
For \(T\to\infty\) form the full lattice masks
\[
 A_T=O_K\cap TU,\qquad B_T=O_K\cap TV
\]
and project to the physical complex place. For every compact Jordan-measurable \(C\subset W\),
\[
 \liminf_{T\to\infty}
 \frac{|\Delta(A_T,B_T)|\sqrt{\log(T^{2d})}}{T^{2d}}
 \ge L_{K/F}|C|.
 \tag{2}
\]
More precisely, all but \(o(T^{2d}/\sqrt{\log(T^{2d})})\) integral norm values \(\alpha\in T^2 C\) occur as actual cross differences' squared norms. Thus (2) holds with \(|W|\) on the right by exhaustion. The word interior refers to actual preimages \(w=a-b\) with \(a\in U,b\in V\); it does not mean the interior of the norm image of their closures.

If W has boundary of measure zero, the corresponding upper bound from \(\mathcal Q(\overline U-\overline V)\) agrees, giving an exact asymptotic. This applies in particular to fixed bounded open semialgebraic windows; see §7 for the closure justification.

Disjoint U,V give disjoint planar configurations because the single field embedding is injective. For the Jordan-measurable masks of §8, equal volumes give asymptotically equal lattice counts. Section 8 proves that arbitrary deletion of a total of o(T^{2d}) points preserves the stated lower bound, by exhibiting a positive-density matching for each interior norm value; no such robustness is assumed without proof.

## 2. Signed regional density of actual integral norms

For a bounded Jordan-measurable region C contained in \(\Omega\) away from coordinate zero, and T tending to infinity,
\[
 \#\{\alpha\in O_F\cap T^2 C:\alpha=Nx,\ x\in O_K\}
 \sim L_{K/F}|C|\,\frac{T^{2d}}{\sqrt{\log(T^{2d})}}
 \tag{3}
\]
whenever C has positive volume. For zero volume the assertion is the corresponding little-o upper bound. Here and below the field and C are fixed.

To see the extension from full signed boxes, let
\[
 \mathcal S=\{z\in\mathbb R^d:\sum z_j=0\}
               \times\{\pm1\}^s,
 \qquad E_N=O_F^\times\cap NK^\times .
\]
The group E_N maps by (log-absolute-value, split signs) into this group. Its image is discrete and cocompact; since r>=1, -1 is not in E_N and the map is injective. For a principal ideal admitting a field-norm generator \(\alpha\), its log shape and split signs together determine one point of the compact quotient \(\mathcal S/E_N\). No independent distribution of signs of the units is presumed.

Take a character of this compact quotient. On \(NP_K\) it evaluates the shape and signs of the generator. Extend it through the finite quotient \(NI_K/NP_K\), and pull back via ideal norm to ideals of K, exactly as for shape characters in the companion. Its infinity part on a principal ideal \((x)\) evaluates the character at the shape and allowed signs of \(Nx\). Such a nontrivial character cannot be a pure norm power. The archimedean norm \(V_K^\times\to\Omega\) is surjective, including all independent signs at split places; diagonal positive real scaling is killed by shape normalization; and weak approximation detects a nontrivial continuous character on principal field elements. Multiplication by an ordinary finite class character does not change this argument.

The fixed Hecke Selberg–Delange comparison of the companion therefore gives joint Haar equidistribution on \(\mathcal S/E_N\) and Lebesgue distribution of the normalized absolute ideal norm on compact radial intervals. Fourier approximation justifies indicator regions having zero boundary measure. The log-coordinate Jacobian is the same in every split-sign component. With Haar measure on the full quotient, this gives identical density per unit Lebesgue volume on each of the \(2^s\) allowed orthants. Summing them recovers exactly the all-sign-box coefficient \(2^s L_{K/F}\) of the companion, thereby fixing the common coefficient as (1). This uses the ordinary ideal group and the actual norm-unit subgroup, not a guessed narrow-class factor.

For a compact region away from all coordinate hyperplanes its absolute ideal norms after dilation lie in a fixed compact subinterval of \((0,\infty)\) after division by \(T^{2d}\). The preceding joint distribution and Jacobian yield (3); equivalently use inner/outer finite rectangular approximations in each orthant. For bounded regions whose closures meet coordinate hyperplanes, first delete neighborhoods of those hyperplanes. Their possible contributions are bounded by the already proved all-sign-box asymptotic in finitely many arbitrarily thin boxes of fixed shape, and then the thickness is sent to zero. The integral-realization exceptional set from the companion remains negligible by its weighted partial-summation estimate.

Primary analytic inputs for this step: M. D. Coleman, Hooley–Huxley contour method II, Theorem 1/§2.3, and III, Theorem 1, as applied through the explicit Hecke Euler products of the companion notes.
https://eprints.maths.manchester.ac.uk/297/1/HooleyHuxleyII.pdf
https://eprints.maths.manchester.ac.uk/299/1/HooleyHuxleyIII.pdf

## 3. The compact orientation quotient, including all real signs

The archimedean norm-one group is
\[
 H=\ker(\mathcal Q:V_K^\times\to V_F^\times)
 \simeq (S^1)^r\times(\mathbb R^\times)^s,
\]
where t in one split factor acts by multiplication by (t,t^{-1}) on its coordinates. Let
\[
 E^1=\{u\in O_K^\times:Nu=1\},\qquad \mathcal T=H/E^1.
\]
The relative logarithms of E^1 form a full lattice in the s split log ratios, by Dirichlet's theorem; complex angular factors and the real sign component group are compact. Thus \(\mathcal T\) is a compact abelian Lie group, possibly disconnected. Keep its entire finite component group.

Every fiber \(\mathcal Q^{-1}(\beta)\), \(\beta\in\Omega\), is an H-torsor: the ratio of any two archimedean vectors of that norm lies in H. Dividing by actual norm-one units gives a torsor for \(\mathcal T\). A finite set of integral representatives of a given norm is called epsilon-dense modulo relative units if its images in that torsor form an epsilon-net for a fixed translation-invariant compatible metric on \(\mathcal T\). Equivalently, for every neighborhood O of the identity in H, one may use nets fine enough that any desired representative is approached after multiplication by an element of E^1 up to a factor in O.

At all places the map
\[
 V_K^\times\longrightarrow H,\qquad y\longmapsto y/c(y)
 \tag{4}
\]
is onto. At a complex place z/bar z covers the unit circle. At a split place (z,w) maps to (z/w,w/z), covering both signs. The map factors onto \(\mathcal T\) through \(V_K^\times/(\mathbb R^\times O_K^\times)\), because scalar reals cancel and a unit multiplier only changes the image by the relative unit u/c(u).

## 4. Principal split-prime orientations and the supply of coupons

If a prime ideal \(Q\) of K is principal, choose any generator y and define
\[
 \omega(Q)=[y/c(y)]\in\mathcal T .
 \tag{5}
\]
It is independent of the generator. The orientations of principal K-primes equidistribute for normalized Haar measure on \(\mathcal T\).

A primary theorem giving exactly the required input is M. Frączyk and A. Szumowicz, *On the optimal rate of equidistribution in number fields*, arXiv:1810.11110v2, §7.2, Lemma 7.2 (printed pp.44–45):
https://arxiv.org/pdf/1810.11110
It counts principal prime ideals in K against a continuous function on \(V_K^\times\) invariant under units and real scalar dilation. Use \(\phi(y)=f([y/c(y)])\). Equation (4) gives a surjective continuous group map from the compact shape quotient to \(\mathcal T\); Haar measure pushes forward to Haar measure, including every finite component. Prime powers of exponent at least two contribute \(o(X)\) in the weighted prime sum for this fixed field. Consequently a nonempty open orientation neighborhood contains a positive lower density of principal K-primes (choose a nonnegative continuous bump there). No estimate uniform in the field or shrinking neighborhoods is used.

Among these K-primes, those over inert F-primes have norm \(q^2\), so their count up to X is \(O_F(\sqrt X)\) (a fixed-field ideal count suffices). The ramified set is finite. Hence every nonempty open orientation neighborhood yields a set of split F-primes p such that a principal \(Q\mid p\) admits orientation in that neighborhood, and
\[
 \sum_{p\text{ in this set}}(Np)^{-1}=\infty.
 \tag{6}
\]
When forgetting the oriented K-prime, each split F-prime arises at most twice; no one-to-one correspondence with rational primes has been assumed.

Fix a finite cover of \(\mathcal T\) by small metric balls whose chosen sample points form an epsilon-net, making the balls sufficiently small that any choice of one orientation from each is still a prescribed slightly coarser net. For each ball let \(\mathscr P_j\) be the eligible split F-primes of (6). We need distinct selected primes, one for each ball. This can be achieved even if the eligible sets overlap: each divergent harmonic sum remains divergent after deleting finitely many primes, and one may either choose disjoint finite batches successively or require sufficiently many eligible divisors per ball. The next argument gives the precise exceptional estimate.

## 5. Almost all norm ideals contain the finite orientation net

Write \(\mathcal I(X)\sim A X/\sqrt{\log X}\) for all integral norm ideals of F (inert exponents even). For a fixed finite set S of split F-primes, the fraction of these ideals divisible by their product satisfies
\[
 \frac{\mathcal I(X/\prod_{p\in S}Np)}{\mathcal I(X)}
 \longrightarrow \prod_{p\in S}(Np)^{-1}.
\]
This follows by multiplication/division by that split ideal, which preserves the inert parity condition. Inclusion–exclusion shows that the divisibility indicators for any fixed finite collection of split primes have the limiting law of independent Bernoulli variables with probabilities \(1/Np\).

Given any error eta>0, choose, for each of the finitely many balls, a finite batch of eligible split F-primes disjoint from all earlier batches and so large that
\[
 \prod_{p\text{ in batch}}(1-1/Np)<\eta/(\#\text{balls}).
\]
This is possible by (6). The limiting proportion of all norm ideals that fail to have a divisor in one of these batches is at most eta by inclusion–exclusion and the union bound. An ideal admitting no system of distinct, appropriately oriented divisors for the balls must fail this test for every such choice. Since eta was arbitrary, its cumulative bad count satisfies
\[
 B_{\rm bad}(X)=o(X/\sqrt{\log X}).
 \tag{7}
\]
No unproved power-saving or uniform angular-prime remainder is required.

This absolute exceptional estimate applies also to the subset of norm ideals possessing an integral norm generator. It transfers to the element count in a box of norm volume O(X): an ideal of norm x has \(O_F((1+\log(CX/x))^{d-1})\) possible generators of each allowed type in a fixed bounded dilated box. For \(x\le\sqrt X\) the total is \(O_F(\sqrt X(\log X)^{d-1})\). Above \(\sqrt X\), for every eta>0 the cumulative bad count is eventually at most \(\eta x/\sqrt{\log x}\). Partial summation against the displayed log polynomial gives
\[
 O_{F,C,d}(\eta X/\sqrt{\log X}),
\]
because the derivative integral is bounded by a constant times
\(\int_0^\infty e^{-u}(1+u)^{d-2}\,du\), with the unweighted d=1 case immediate. Send eta to zero. Thus the exceptional ELEMENT count is also \(o(X/\sqrt{\log X})\). A global factor \((\log X)^{d-1}\) was not applied to (7).

## 6. Turning the prime divisors into an orientation net of integral representations

Let alpha=Nx be an actual integral norm having an ideal with the chosen divisors. At the selected split p, write \(pO_K=Q\,c(Q)\), with \(Q=(y)\) the appropriately oriented principal prime. The ideal of x has nonnegative valuations at Q and c(Q), with their sum \(v_p(\alpha)\ge1\).

First move every such selected Q valuation to its conjugate: if \(v_Q(x)=m\), replace x by
\(x(c(y)/y)^m\). This preserves its norm alpha and removes m nonnegative Q factors, adding m factors at c(Q); the result is integral. Distinct p do not interact. We obtain an actual common baseline \(x_0\) with \(v_{c(Q)}(x_0)\ge1\) for every selected oriented prime.

For each selected y, the single switch
\[
 x_j=x_0\,y/c(y)
\]
is an algebraic integer with norm exactly alpha. Its orientation relative to \(x_0\) is the corresponding \(\omega(Q)\). The collection of these orientations is the prescribed net. Multiplying any x_j by any \(u\in E^1\) preserves both integrality and alpha. This proves the orientation statement for almost every actual norm, with no unsupported assumption that an arbitrary field norm is already integrally represented. The latter distinction was dealt with separately in the fixed-field coefficient proof.

## 7. From a norm net to exact cross differences inside the windows

Write the dilation parameter as T. Fix a compact C inside \(W=\mathcal Q(U-V)\cap\Omega\). For each \(\beta_0\in C\), choose \(a_0\in U,b_0\in V\) with \(w_0=a_0-b_0\) and \(\mathcal Q(w_0)=\beta_0\). All coordinates of w_0 are nonzero. Choose open balls about a_0 and b_0 compactly contained in their respective masks.

There is a continuous local section \(w(\beta)\) of \(\mathcal Q\) about \(\beta_0\) with \(w(\beta_0)=w_0\): at a complex coordinate scale w_0 by the positive square root of the norm ratio; at a split pair hold one coordinate fixed and scale its partner by the norm ratio. Shrink the neighborhood so that \(w(\beta)\) remains close to w_0, and ratios at split places remain nonzero. A finite subcover of C supplies finitely many such local sections, uniformly bounded in size and with a common positive margin for writing each nearby vector as a difference of interior points.

Take a neighborhood O of 1 in H small enough that multiplying any of these finitely controlled section values by O leaves that positive margin. The quotient map \(H\to H/E^1\) is open; so a sufficiently fine fixed net in \(\mathcal T\) ensures that any good norm \(\alpha\in T^2 C\) has an integral representative z with
\[
 z/T=w(\alpha/T^2)\,h,\qquad h\in O.
\tag{8}
\]
In detail, all normalized representatives z/T have norm \(\beta=\alpha/T^2\). Divide the desired section value by any baseline representative to get an element of H, choose a net point close to its class, and adjust the corresponding integral representative by a relative unit. This realizes the discrepancy in O itself, not just in the compact quotient.

Let the local section have centers a_0,b_0 as above. A fixed Euclidean covering radius of the Minkowski lattice O_K gives an integral lattice point p within uniform bounded distance of \(Ta_0\). For T large, p/T belongs to the interior ball in U. The integral point \(q=p-z\) then satisfies \(q/T\in V\) by the common margin in (8). Thus \(z=p-q\) and its norm alpha is an actual cross squared distance. Different alpha are distinguished by the physical F embedding; taking the square root preserves cardinality.

There are \(o(T^{2d}/\sqrt{\log(T^{2d})})\) exceptions by §5. Combining with (3) proves (2). The set W is open in \(\Omega\) because the norm map is a submersion on the nonzero-coordinate locus. Inner exhaustion by finite unions of closed boxes in W gives the lower bound with \(|W|\), without requiring W itself to have a regular boundary.

For the upper bound, every represented cross norm is in
\(T^2\mathcal Q(\overline U-\overline V)\).
For bounded open masks, compactness and continuity give
\[
 \mathcal Q(\overline U-\overline V)
   =\overline{\mathcal Q(U-V)}=\overline W.
\]
For the last equality, the nonzero-coordinate locus is dense in the open difference set U-V and continuity gives approximation of every image value. This topological equality of closures does NOT assert that every interior point of the closed image belongs to W. If \(\partial W\) has zero d-dimensional measure, outer Jordan approximation and (3) give the matching upper bound, with possible coordinate hyperplanes negligible as in §2. For bounded open semialgebraic U,V, W is bounded semialgebraic and has null boundary, so the exact asymptotic applies.

## 8. Balanced masks, exact asymptotic constant, and limitations

Assume U,V are disjoint bounded open Jordan-measurable masks with equal positive volume v. Then
\[
 |A_T|,\ |B_T|\sim n_T=\frac{vT^{2d}}{\operatorname{covol}(O_K)},
 \qquad \operatorname{covol}(O_K)=2^{-r}\sqrt{|\Delta_K|}.
\]
The lower bound survives arbitrary deletions of a total of \(o(T^{2d})\) points from the two masks. Fix a compact target C as in §7. The finite local-section cover and uniform endpoint margins give a radius \(\rho_C>0\) such that for each good alpha and the specific integral representative z chosen in (8), the intersection
\[
 U\cap (V+z/T)
\]
contains a full Euclidean ball of radius \(\rho_C\). Its center can be chosen from the finite collection of local source centers \(a_0\): shrink the orientation tolerance and patch neighborhoods if necessary so that the margin still includes that whole ball.

After scaling, every lattice point \(p\) in this ball of radius \(T\rho_C\) yields the pair \((p,p-z)\) in the two masks. A bounded fundamental domain or the ordinary ball lattice-point estimate gives \(\gg_{K,C}T^{2d}\) such points uniformly over these centers. For a fixed z these pairs form a matching between the two colored copies of the masks: different p give both different first endpoints and different second endpoints. Each deleted point eliminates at most one pair in this matching in its color. Consequently a total of \(o(T^{2d})\) deletions cannot eliminate the distance corresponding to any of these good alpha once T is sufficiently large. The common lower count is uniform for alpha in the fixed C. Exhaust C only after taking this fixed-C limit.

In particular, if exact equality of cardinalities is desired, remove the discrepancy between the equal-volume Jordan-measurable masks from the larger color in any fashion. The discrepancy is \(o(T^{2d})\), so this trimming preserves the lower bound. The full masks give the same upper bound for all their trimmed subsets.

For such full-window masks the liminf of the actual normalized cross palette obeys
\[
 \liminf
  \frac{|\Delta(A_T,B_T)|\sqrt{\log n_T}}{n_T}
 \ge L_{K/F}\operatorname{covol}(O_K)\frac{|W|}{v}.
\]
Under the null-boundary condition the inequality is equality. Since removing coordinate hyperplanes changes no d-dimensional volume, the sharp correlated-window inequality of blob40842b85cafd27e3f402fa2925a2a7262ce6bd19 yields
\[
 L_{K/F}\operatorname{covol}(O_K)\frac{|W|}{v}
 \ge L_{K/F}\,(2/\pi)^r\sqrt{|\Delta_K|}.
\]
Here \(L_{K/F}\) already contains \(1/\sqrt{\Delta_F}\). This converts the archimedean geometric lower bound into an ACTUAL fixed-field leading-coefficient obstruction for the complete regular lattice-window family, rather than for arbitrary sparse subsets.

No uniform rate in the field, the number of windows, the network of coupon primes, the desired angular accuracy, or a shrinking/rough boundary has been obtained. It does not exclude a degree-growing/radius-preasymptotic construction or a sparse arithmetic selection within a window. It does not solve Erdos661.erdos_661.


Independent review receipt: the analytic reviewer checked the full preceding draft fd163aa6d2bec6c46bb76b65a30b78a12fe1626d, including the primary principal-prime angular theorem, all sign components, the disjoint finite coupon batches, the ideal-to-element little-o estimate, and the integral switches/endpoint argument. This revision qualifies the lattice-count assertion by Jordan measurability and makes the many-pair matching argument for arbitrary negligible trimming explicit.
