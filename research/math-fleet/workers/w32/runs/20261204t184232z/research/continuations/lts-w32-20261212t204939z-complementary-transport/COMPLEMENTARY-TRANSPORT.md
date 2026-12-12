# Complementary denominator transport across every ordered class pair

Research only. Run lts-w32-20261212t204939z-complementary-transport. Starting exact worker head 357a3d2ad01dd4f361d38ee7e16d75b70fad0ef6. Operations generation 152 is held by lts-w32-20261212t195019z-overlap-lattice until 2026-12-12T21:31:09Z at the initial read. This is disjoint delegated construction research, not an operations claim or an aggregate checker edit.

## Construction with genuinely shared actual labels

Choose g>=2 nonunit Gaussian integers gamma_i with pairwise coprime odd squarefree norms P_i, all rational prime factors split. Choose H a nonempty finite set of positive odd integers coprime to Q=product_i P_i. Write G=product_i gamma_i. For each ordered pair i!=j and h in H let t=conj(gamma_i gamma_j) h. Solve gamma_j u = t mod gamma_i, possible by coprimality. Choose a representative u/gamma_i with real and imaginary parts initially in [-1/2,1/2], then add 1 if necessary to make u even modulo 1+i. Thus |u/gamma_i|<=2. Put v=(gamma_j u-t)/gamma_i, an integral Gaussian integer, odd modulo 1+i since the gammas and h are odd.

Include u and u+2gamma_i in the numerator set U_i and v-gamma_j in U_j. Let A_i=(1/gamma_i) U_i, A=union_i A_i, B=A+1 and B_j=A_j+1. All A numerators have even parity and all B numerators odd; scaling by G preserves this parity. Each class i has *exact* reduced common rational coordinate denominator P_i: at any Gaussian prime pi dividing gamma_i, u is nonzero mod pi since gamma_j and t are units there. Likewise v is nonzero mod each prime dividing gamma_j, by the same defining equation. Adding integer translations preserves this nondivisibility, so the reduced Gaussian denominator is gamma_i, and the reduced rational common coordinate denominator is P_i (squarefree, one orientation per split prime). Hence classes are disjoint and the two colors are disjoint and balanced. Their cardinal n satisfies n<=3g(g-1)|H| by the number of inserted elements.

The selected actual edge between a=u/gamma_i and b=v/gamma_j satisfies

    a-b = (conj(gamma_i gamma_j)/(gamma_i gamma_j)) h,

so N(a-b)=h^2. In particular *each* of the |H| labels is attained across *every* ordered off-diagonal class pair, not merely in a necessary congruence or an upper envelope. This gives g(g-1)|H| actual edge certificates (instances, not distinct labels). All mixed edges, including i=j, must still enter the complete palette.

## The single-step denominator reappearance obstruction

The other inserted point a+2 gives an actual edge to the same b, with numerator t+2 gamma_i gamma_j over gamma_i gamma_j. For each p|P_iP_j, the numerator is nonzero modulo the orientation dividing gamma_i gamma_j by the same coprimality used above; it is nonzero modulo the conjugate orientation because the t term vanishes there and 2 gamma_i gamma_j is a unit. Therefore the reduced denominator of the squared-distance label N(a+2-b) is exactly P_iP_j. Different unordered pairs of classes give disjoint selected label subsets by pairwise coprimality of the P_i. For a fixed unordered pair, writing c=Re(conj(gamma_i gamma_j)/(gamma_i gamma_j)), the labels as h varies are h^2+4ch+4. We have c>-1, since otherwise gamma_i gamma_j is purely imaginary, contradicting its nonsquare squarefree norm. For positive odd h<k, the difference is (k-h)(k+h+4c)>0, because k+h>=4. Thus all |H| selected shifted labels are distinct for each pair. This proves the rigorous lower bound

    K >= binom(g,2)|H| >= n/6.

This family cannot solve the root even with unbounded simultaneous cross-class reuse and growing numbers of classes. The translations are included as part of the explicit construction, not asserted unavoidable for arbitrary masks; omitting or replacing them is a separate problem. This proof is for the complete *attained* spectrum.

## Active period and unbounded multiblock family

Multiply by G to obtain integral coordinates. Same-point translation gives attained integral squared label Q. The selected shifted edge has exact physical squared-label denominator P_iP_j, hence after scaling by Q its squared norm is not divisible by any p in those two classes. Every prime of Q belongs to some such pair; the spectrum gcd is exactly 1. Every prime is active after common-factor normalization. All physical points before scaling have modulus at most max(H)+4 by the representative estimate and |a-b|=h. Thus after scaling the radius divided by the period Q is at most (max(H)+4)/sqrt(Q), which can be arbitrarily small.

One may take the gamma_i as products of chosen orientations of arbitrarily separated finite split-prime blocks, and make sum_{p|Q} log(p)/p arbitrarily large (divergence follows from the prime number theorem in the progression 1 mod 4, or the Gaussian Mertens estimate in the earlier collision note). For any finite H, choose only primes > max(H), choose each block's mass as large as desired and the next block's lower cutoff arbitrarily far away. Increase H and the number of blocks along a sequence. The lower bound proves n grows when g(g-1)|H| grows, since K<=n^2; the palette obstruction holds for the entire family irrespective of mass and separation. The finite experiment is not the proof of the mass claim.

## First exact experiment

transport.py enumerates all mixed edges and separately every selected edge, plus four per-class unit-rotated controls preserving each B endpoint's radius and exact denominator. All 16 cases are balanced, primitive, and genuinely subperiod. Each constructed spectrum is smaller than all four controls. Total 650694 complete mixed edges in the constructions; each of four controls also enumerates exactly that many. 1040 ordered transport instances; 520 distinct shifted full-denominator witnesses counted across configurations. Examples (n, complete K, best control K, shared off-diagonal labels): (34,486,641,2), (144,10020,12693,5), (245,31135,40313,5), (371,75349,96834,5), (348,76152,97928,6). Last case uses five two-prime disjoint blocks with Q=36224581153109841372205, all 82 observed denominator classes and 44 integer physical labels counted exactly. No improvement over the standard square grid is claimed. The controls deliberately disrupt same-translation symmetry, not an optimal competitor. Local executed Python source SHA256 be1eaca8d935b6deb0d9873c90624a5d91cd2ee7d9b685867028ba86cf73356c; Git blob 81e87e3a22aec31bdd7bb41ce3e998abd9dbd764. Generated results.json SHA256 833139ada8fe9c4a2ad9ec07b1020b6da63270ef493fd079409e67c81854713e (full numeric output reproducible from source). First exploratory composite case had h=(1,2),(3,2) not coprime to Q, so replaced with real coprime odd integers before the certified experiments. No claims rely on that trial. Independent replay and Lean interfaces are separate follow-ups.

No full root acceptance; no official checker run or PR. Latest foreground 868-declaration research receipt is already archived, not replicated by this delegated run.
