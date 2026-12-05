# Exact prescribed holes near a maximizing interval

Write \(Y(x)\) for the canonical largest length of an interval covered by choosing one residue at each prime through \(x\). A set of protected sites is admissible if it omits a residue at every prime. All positions below are integers. Logarithms are natural.

## A transfer with a growing number of fixed positions

Fix \(B>0\). For some absolute \(\kappa>0\) and every sufficiently large \(x\), put
\[
 L=\log x,\quad x\le H,\quad R=H/x,\quad S=R L^{B+6}.
\]
Suppose \(Y(x)\ge H+\lceil\sqrt x\rceil\). For **every** admissible \(D\subset[1,H]\) of size \(k\) with
\[
                1\le k\le {\kappa L\over\log S},
\]
one can choose a congruence class at each prime through \(x+\lceil x/L^B\rceil\) so that the set of uncovered positions on \([1,H]\) is exactly \(D\). The positions in \(D\) can be specified independently of the input cover. The case \(D=\varnothing\) follows by restriction of that cover.

François Brunel proved the polylogarithmic height case with \(k\) of order \(L/\log L\), established a small power range for bounded translated shapes, and gave a block-sieve proof in fixed dimension. He also used movable centers to find long chains of nearly equal neighboring gaps at the unrestricted extremal height. Here the block sieve has growing dimension, the locations are exact, the cutoff increases by \(O(x/L^B)\), and the range for \(k\) depends on the actual ratio \(H/x\). [Brunel, prescribed patterns at polylogarithmic heights](https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/couverture_par_echelles_687.tex#L9543-L9598) · [Brunel, translated shapes and block sieve](https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/couverture_par_echelles_687.tex#L10172-L10242) · [Brunel, movable centers near a maximizing height](https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/couverture_par_echelles_687.tex#L9418-L9511)

### Counting usable translations

Fix an input full cover on \([1,H+\lceil\sqrt x\rceil]\). Sample translations \(0\le t\le\lceil\sqrt x\rceil\). At \(p\le2k\), choose a single compatible residue for \(t\) so that all points \(t+D\) avoid the input row; such a class exists by admissibility. The resulting progression has step \(W=\prod_{p\le2k}p=\exp(O(k))=x^{o(1)}\) and \(N=x^{1/2-o(1)}\) terms. On it impose avoidance of the input rows at \(2k<p\le S\). The number \(\nu(p)\) of prohibited residues is at most \(k<p/2\). Put \(V=\prod(1-\nu(p)/p)\) over this range. Then
\[
   V\ge\exp(-O(k(1+\log\log S)))=x^{-o(1)}
\]
uniformly because \(\log S\ge(B+6)\log L\) and \(k\log S\le\kappa L\).

For the main progression and every subprogression specified by a single class modulo a prime \(S<p\le x^{1/8}\), the number of valid shifts is between \(\tfrac12 M V\) and \(2M V\) for all large \(x\), where \(M\) is its length. To check the constants, group the sieving primes by the bands \((S^{2^{-j-1}},S^{2^{-j}}]\), retaining their indices and truncating at \(2k\). Each band has \(\lambda_j=\sum \nu(p)/p\le Ck\) by Mertens and \(V_j=\prod(1-\nu(p)/p)\ge e^{-2Ck}\). Choose even truncation orders \(m_j=2\lceil C'(k+j+1)\rceil\). For large absolute \(C'\), the expected next elementary symmetric term is at most
\[
            \lambda_j^{m_j+1}/(m_j+1)!\le 2^{-j-8}V_j.
\]
These expectations are for independent uniform residues. Let \(U_j\) be the pointwise even Bonferroni upper bound for the true band indicator \(I_j\), and \(E_j\) its nonnegative next binomial term. Thus \(0\le I_j\le U_j\) and \(U_j-I_j\le E_j\). The product upper bound and the pointwise lower bound
\[
         \prod U_j-\sum_j E_j\prod_{i\ne j}U_i
                      \ \le\ \prod I_j
\]
have independent expectations between \(0.9V\) and \(1.1V\), by the summable relative errors and band independence. Only the inequalities in the appropriate directions are needed.

Expansion into prime intersections uses moduli
\[
        d\le S^{\sum_j 2^{-j}(m_j+1)}\le S^{C''(k+1)}.
\]
A squarefree modulus in the product has at most \(m_j\) chosen primes in each band. In a correction term it has \(m_j+1\) in one designated band, so the expansion's coefficient magnitude is at most one. CRT on any of the progressions gives a counting error at most \(\prod_{p\mid d}\nu(p)\le k^{\omega(d)}\). For \(U=S^{C''(k+1)}\),
\[
   \sum_{d\le U}k^{\omega(d)}
       \le U \prod_{p\le U}(1+k/p)
       \le U\exp(k\log\log U+O(k))=x^{O(\kappa)}.
\]
One may bound the first sum by expanding the divisor weights \((k-1)^{\omega(e)}\) on squarefree divisors \(e\mid d\). Since \(U\le x^{2C''\kappa}\) and \(k\le\kappa L/((B+6)\log L)\), an absolute \(\kappa\) can make the entire rounding error at most \(x^{1/8}\). The shortest subprogression has \(M\ge x^{3/8-o(1)}\) terms, so \(x^{1/8}=o(MV)\). This proves the two-sided shift estimate.

### Erasing old rows and covering the exposed sites

Choose \(t\) uniformly among all usable shifts. No row through \(S\) hits \(t+D\). For \(S<p\le x^{1/8}\), at most \(k\) translation residues are bad. The subprogression count just proved bounds the probability of hitting the input row by \(O(k/p)\). At \(p>x^{1/8}\), the elementary bound is \(O(kV^{-1}(1/p+1/N))\). An erased row originally covered at most \(H/p+1\) positions of \([1+t,H+t]\). Summing over primes bounds the expected total number exposed, even counting overlaps repeatedly, by
\[
 O(k(H/S+\log\log x))+
 x^{o(1)}\left(H x^{-1/8}+\log\log x+
                         (H\log\log x+x)/N\right).
\]
Here \(\sum_{p>S}p^{-2}\le O(1/S)\) suffices. Since \(k\ge1\) forces \(S\le x^\kappa\), we have \(H\le x^{1+\kappa}\); take \(\kappa<1/16\). The first term is \(O(x/L^{B+5})\) because \(S=(H/x)L^{B+6}\) and \(k\le L\). The other terms are power-saving in \(x\). Some shift therefore exposes \(o(x/L^{B+1})\) sites.

Each erased old row can choose a new residue avoiding \(t+D\); all erased primes exceed \(S>k\). Keep all other old rows. For an exposed site \(e\notin t+D\), each difference \(e-(t+d)\) is nonzero of absolute value at most \(H\). As \(H<x^2\), it has at most one prime divisor larger than \(x\). Thus each repair site excludes at most \(k\) fresh primes. The classical prime number theorem with its logarithmic-power error supplies \((1+o(1))x/L^{B+1}\) fresh primes through \(x+x/L^B\). Successively assign distinct eligible primes to all exposed unprotected sites, and assign other rows to avoid the protected ones. Translate the assignment by \(-t\) and restrict to \([1,H]\). The uncovered set is exactly the prescribed \(D\).

## Almost all cutoffs at the genuine extremal scale

For a fixed \(B>3\), set \(u=\lfloor x-2x/(\log x)^B\rfloor\). Outside a set of natural density zero,
\[
      Y(u)\ge (1-O(1/\log x))Y(x).
\]
Indeed, on \(X\le x\le2X\) let \(h=4/(\log X)^B\) and \(F(t)=\log(1+Y(\lfloor e^t\rfloor))\). It is nondecreasing and \(F(t)=O(t)\) by the established polynomial Jacobsthal upper bound. The integral of \(F(t)-F(t-h)\) over the corresponding dyadic logarithmic interval is \(O(h\log X)\), by monotonicity and cancellation of the overlapping integrals. The measure where this difference exceeds \(1/\log X\) is \(O((\log X)^{2-B})\). The same density bound for integer cutoffs follows by comparing each integer's full unit cell with a shift \(h\) that also absorbs the rounding: for \(s\in[x,x+1)\), \(\lfloor s e^{-h}\rfloor\le u\) uniformly for all sufficiently large \(X\). Conversion from logarithmic measure in a dyadic interval to ordinary counting costs at most a constant factor after normalization. Dyadic summation gives natural density zero.

At all the other cutoffs take \(H=Y(u)-\lceil\sqrt u\rceil\). The known superlinear covering lower bound ensures \(H\ge u\) and \(H=(1-O(1/\log x))Y(x)\). Applying the theorem at \(u\) uses primes only through \(x\). Consequently, at density-one cutoffs, **every admissible pattern** in this one near-maximal interval, of size at most a fixed sufficiently small multiple of
\[
            {\log x\over \log((Y(x)/x)(\log x)^{B+6})},
\]
can be the exact set of holes at the **same** cutoff \(x\) (a separate assignment for each requested pattern). For subpower ratios \(Y(x)/x=x^{o(1)}\) this permits a number of prespecified sites tending to infinity. The unmarked length is defined by the actual maximum and is independent of the chosen pattern. The argument leaves the size of \(Y(x)\) itself undetermined. The growing-dimension block and repair estimates were independently reviewed. Brunel also used a monotonicity and density argument for a single movable central hole; see his manuscript immediately before the long-chain construction.

## Fixed-size patterns and the allowed translation margin

Here is a more precise fixed-dimension version. Write \(M=Y(p_n)+1\) for the largest gap in the reduced residues modulo the \(n\)-th primorial. Let \(h\ge2\) be fixed and let \(\beta_h\) be the dimension-\(h\) lower sifting limit of Diamond, Halberstam and Richert. Fix \(0<\lambda\le1\) and \(\tau>1-\lambda/\beta_h\). Every admissible \(h\)-point pattern with span at most \(M-T-2\) occurs as consecutive reduced residues at the level \(n+\lceil M^\tau\rceil\) for all sufficiently large \(n\), provided there is room for \(T\) translations with \(T=M^{\lambda+o(1)}\). It suffices that \(1\le T\le M/2\). In fact one can prescribe the absolute holes throughout a full window of length \(M-1-T\) before applying CRT. The choices may vary with the requested pattern.

To see this, restrict an actual maximizing covered interval to the indicated window, shifted by an integer in \([0,T]\). Pick \(w=M^a\) with \(1-\tau<a<\lambda/\beta_h\), taking \(a>0\). Choose a level \(T^{1-\epsilon}\) with \((1-\epsilon)\lambda/a>\beta_h\). The fixed-dimension lower sieve leaves \(\gg_h T/(\log M)^h\) translations sparing all protected sites at primes through \(w\) (or all old primes if the cutoff is smaller). The local number of prohibited residues is at most \(h\) and less than each prime by admissibility. These give the uniform dimension-\(h\) upper product condition and the lower local density \(\gg_h(\log M)^{-h}\). The CRT error at \(d\) is at most \(h^{\omega(d)}\); coefficients bounded by \(C_h^{\omega(d)}\) cause total error \(O_h(T^{1-\epsilon}(\log T)^{O_h(1)})\). Thus all hypotheses of the lower sieve hold, with positive lower sieve function. [Diamond and Halberstam, *A Higher-Dimensional Sieve Method*, Theorem 9.1](https://doi.org/10.1017/CBO9780511542909) · [Diamond, Halberstam and Richert, lower sifting limits](https://www.sciencedirect.com/science/article/pii/S0022314X97921661)

Each old prime \(p>w\) hits a protected site on proportion \(O_h((\log M)^h(1/p+1/T))\) of these translations. Its entire old row exposes at most \(M/p+1\) sites. Summing shows that the expected repair budget is
\[
  \ll_h (\log M)^h\left(M/w+\log\log M+
                         (M\log\log M+p_n)/T\right).
\]
Here \(p_n=O(M)\), for instance by the known superlinear lower bound. The budget is \(o(M^\tau)\). The polynomial bound \(M\ll p_n^{O(1)}\) ensures only \(O_h(1)\) primes \(>p_n\) are ineligible at each exposed site. The same fresh-prime matching and translation as above therefore suffice. By CRT any resulting residue assignment is a translate of the primorial's units; an interval whose exact holes are the selected points realizes them in order as consecutive units.

Mario Ziller studied the missing even gaps in consecutive primorial units. Yi Yu's December 2026 preprints state full-span transfer for fixed \(h\) with lag exponent \(\tau>\beta_h/(1+\beta_h)\), as well as earlier power-saving transfer with a square-root end margin. The two-parameter estimate above records the role of the allowed margin; it makes no claim about the entire gap spectrum at the next primorial. At \(\lambda=1\), taking \(T=M/\log^B M\) permits the smaller exponent \(1-1/\beta_h+\epsilon\) on a near-full span. At \(h=2\) every positive even difference is an admissible two-point pattern. The growing-dimension result above addresses a different uniformity requirement. [Ziller, *On differences between consecutive numbers coprime to primorials*](https://arxiv.org/abs/2007.01808) · [Yi Yu, fixed patterns at a power-saving lag](https://aixiv.online/abs/2612.01403) · [Yi Yu, transfer with a square-root margin](https://aixiv.online/abs/2612.00816)
