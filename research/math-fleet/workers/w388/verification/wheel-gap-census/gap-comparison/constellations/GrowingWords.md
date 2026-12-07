# Consecutive gap words at the extremal covering height

Let P(x) be the product of the primes at most x. List its reduced residues in increasing order from 1 to P(x)-1. For fixed k ≥ 2 let C_k(x) count the distinct words of k-1 adjacent gaps in this finite list. A word is counted once regardless of its multiplicity. Its ordered gaps determine its vector of partial sums and conversely. Write Y for the registered Erdős 687 covering height, L=log x and L₂=log L. For sufficiently large x the following paper deductions hold.

1. With u=⌊x(1−L^(−5/2))⌋ and H=Y(u), one has C_k(x) ≫_k (H L₂/L)^(k−1). Outside a set of finite logarithmic measure one can use H=Y(x), by the Stieltjes estimate in SpectrumLinearDensity.md.
2. For each fixed 0<ε<1, C_k(x) ≫_{k,ε} min(Y(⌊x/2⌋),x^(2−ε))^(k−1). On this strictly subquadratic range the count has positive density in the entire space of possible words.
3. Always C_k(x) ≤ (Y(x)+1)^(k−1), since the interior of each individual gap is covered. Thus, for positive nondecreasing F with F(2x)=O(F(x)) and F(x)=O(x^(2−η)) for some fixed η>0, the statement Y=Θ(F) is equivalent to C_k=Θ(F^(k−1)). In the reverse direction choose ε<η, apply statement 2 at 2x and eliminate its power cap using the assumed upper bound. To deduce Y≫F use statement 3. A fixed explicit matching F for the prize question remains unknown here.

These claims concern increasing word sizes in a fixed-dimensional box with side proportional to an actual extremal height. Holt and Rudd developed recurrences for populations of fixed-sum gap constellations in successive wheels; Holt treated feasible repeated-gap words. Brunel's archived rich-set construction already protects several selected sites in one cover. The quantitative input for presieving at full height is the cited Jacobsthal survivor estimate. The small-spectrum bound below uses Ramaré's prime-band Selberg envelope. [Holt–Rudd](https://arxiv.org/abs/1312.7569) · [Holt](https://arxiv.org/abs/1503.00231) · [Brunel](https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/couverture_par_echelles_687.tex#L9498-L9523) · [OpenAI, Theorem 1.2](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/build/sections/introduction.tex) · [Ramaré, §§4–5](https://ramare-olivier.github.io/Maths/RestrictionTheory-IJM-06.pdf)

## Physical realization with a common anchor

Choose k ordered, pairwise disjoint arms of length ≍_k H inside [1,H], leaving ≍_k H space between adjacent arms. At full height put v=(loglog x)/2, Q=∏_{p≤v}p and θ₀=φ(Q)/Q. The uniform cheap-site bound of FullHeightGapWindows.md applies separately to each arm and each residue r mod Q avoiding the original small-prime rows. In each eligible class it gives ≫_k J L₂/(θ₀ L²) sites, where J is the arm length divided by Q. Each has cost o(x/L^(7/2)) at the indicated vanishing reserve, as in SpectrumLinearDensity.md. These sites avoid the original rows through z≈√J log J/4. For any choice of one site from each arm, simultaneously move the old rows that meet any of the k marks. At most the sum of their costs many nonmarked sites require repair. There are ≍x/L^(7/2) fresh primes, and at each repair site at most O(k) of them can divide a nonzero difference from a mark. Use distinct safe primes greedily. Each erased or unassigned prime can avoid all marked residues: primes ≤z retain their old rows, and all other primes exceed k. Consequently the k marks are the exact holes in the covered interval. Every intervening gap exceeds 2, so the cyclic word cannot use the unique period seam (the seam joins P(x)−1 to P(x)+1). It is present in the actual finite list.

A residue offset pattern h=(0,h₂,…,h_k) modulo Q admits a common anchor precisely when these offsets omit a class mod every p|Q: the original excluded class for the anchor merely translates this condition. All p>k satisfy it automatically. A fixed positive proportion (depending on k) of all Q^(k−1) offset patterns are eligible; for example it suffices that all offsets vanish modulo every prime ≤k. For each eligible pattern choose one consistent class in each arm. The following argument counts the distinct actual offset vectors in this one coarse class. Distinct coarse offset patterns give disjoint answers.

## Conditional collision entropy on one fine-index fiber

On a cyclic group of order N use normalized counting measure, normalized Fourier transform and normalized convolution. Suppose each nonempty A_i lies in an index interval of length ≤N/4 and omits arbitrary prescribed prime classes throughout B<p≤N^(1/4). Put θ=∏_{p≤B}(1−1/p), f_i=θ log(N)·1_(A_i), and a_i=Ef_i. The small-spectrum estimate in SpectrumLinearDensity.md gives, for any m frequencies,
    
    ∑_F |f̂_i|² ≪ a_i(1+θ log(2m)),      a_i ≪ 1.

For any fixed s>2 integration of level sets gives ∑|f̂_i|^s ≪_s a_i^(s−1)[1+θ log(2+1/a_i)]. Indeed m(t)t²≪a_i(1+θlog(2m(t))) implies log(2m(t))≪log(2+a_i/t²) on nonempty levels, and t≤a_i. Integrate s t^(s−1)m(t) and substitute t=a_i v; ∫₀¹ v^(s−3)|log v|dv is finite.

Take s=2k/(k−1) and r_i=f_i*reverse(f_i). Inverse Hausdorff–Young gives ||r_i||_k ≤ (∑|f̂_i|^s)^((k−1)/k). For independent uniform X_i∈A_i write D=(X_2−X_1,…,X_k−X_1) mod N. Two input tuples give the same D exactly when they differ by a common translation. Counting such pairs, equivalently multiplying the k autocorrelations and averaging the translation, yields

    Pr(D=D') = [E_u ∏_i r_i(u)] / [N^(k−1)∏_i a_i²].

Hölder bounds the numerator by the product of the k norms. Shannon entropy dominates order-two Rényi entropy, by Jensen. Therefore, with γ=(k−1)/k,

    H(D) ≥ (k−1)log N + γ∑log a_i
                 −γ∑log(1+θ log(2+1/a_i))−O_k(1).                  (1)

Here H(D) is Shannon entropy, distinguished by its argument from the interval length H. Modular difference vectors suffice: different such vectors from the same fiber give different physical words.

## Entropy of translates of units with large prime factors

The following finite lemma allows simultaneous control of all k sites. Let M be squarefree, U=(Z/M)ˣ and R_i independent random variables on U with arbitrary laws. Let E_i=log φ(M)−H(R_i) and S=∑_{p|M}p^(−2). For any chosen index j, the vector Z of all differences from R_j satisfies

    H(Z) ≥ ∑_{i≠j}H(R_i) +(k−1)log(M/φ(M))
                  −O_k(S+√S∑_i√E_i).                               (2)

Fixed translates of these unit sets are allowed after subtracting the fixed shifts. The finite proof is supplied here. Expose the CRT coordinates in any order. In the entropy chain for the difference vector, conditioning instead on *all* preceding input coordinates can only decrease the summands. Given those input coordinates, the k present coordinates are independent. At a current prime p let μ_i denote their laws on nonzero elements, and e_i=log(p−1)−H(μ_i) their conditional deficits. Write X_i for the current coordinates and Z_i=X_i−X_j, i≠j. Conditional on X_j the differences have total entropy ∑_{i≠j}H(μ_i). Their gain is the mutual information I(X_j;Z).

Given Z, the posterior of X_j avoids every −Z_i because X_i≠0. Its relative entropy to its prior μ_j is at least −log(1−μ_j({−Z_i:i≠j})), by conditioning the prior on the allowed support. In particular the expected gain is at least the probability that an independent copy X'_j equals one of these forbidden values. For each i≠j write A_i for the event X'_j+X_i=X_j. Under k+1 fully uniform inputs on F_p this event has probability 1/p, even upon fixing any one of the inputs. Each pair of distinct events has joint probability 1/p², by fixing X_j,X'_j.

Cap each of the k+1 input laws pointwise at 1/p, without renormalizing, including the independent second copy of μ_j. The missing mass γ_i equals its total variation distance to the all-field uniform law, at most 1/p+√(e_i/2) by the triangle inequality and Pinsker relative to the nonzero uniform law. Under the resulting product submeasure each event A_i retains at least (1−∑γ_l)/p, where the j term is counted twice. To see this, compare with all-uniform inputs and telescope the replacements. At a changed coordinate of lost mass γ_l the other factors are at most uniform, and their uniform conditional probability of A_i is 1/p. Each pair intersection is at most 1/p². The true product measure dominates the capped product measure on positive events. The first two Bonferroni terms on that *same capped measure* thus give

    I(X_j;Z) ≥ (k−1)/p − O_k(p^(−2) + (∑√e_i)/p).

Replacing 1/p by −log(1−1/p) only costs O(1/p²). Sum over primes and average the preceding inputs. The entropy chain for each input gives ∑_p E(e_i,p)=E_i. Cauchy–Schwarz bounds the summed square-root errors by √S∑√E_i, proving (2). Differences from any two anchors are related by a bijective linear change on the vector group. Thus one may average (2) over j, replacing its first sum by γ∑H(R_i). This deduction concerns the entropy of joint differences of units; Matomäki's separate two-set cardinality theorem in SpectrumLinearDensity.md gives another proof for k=2. [Matomäki, finite Theorem 3.3](https://users.utu.fi/ksmato/papers/SumsetsOfPrimes.pdf)

## Reassembling the fibers

In the fixed coarse pattern put B=√(log J), M=∏_{v<p≤B}p, ρ=φ(M)/M. Then M=J^o(1), θ=θ₀ρ≍1/L₂. Split each coarse arm's index set by its fine index residue modulo M. Use one common N≍J/M at least four times the length of every resulting fiber. After subtracting fixed arm and residue offsets the conditions for (1) hold on each fiber. The early excluded classes allow exactly one translate of the units modulo M for each arm. Define a_i(r) to be θ log(N) times the count in the r-fiber divided by N. The a_i(r) are uniformly bounded. Their uniform mean over the allowed classes satisfies ā_i ≫_k δ=L₂/L, by the coarse population estimate and θ=θ₀ρ.

Choose a marked site uniformly and independently in each coarse arm. Its residue R_i has probability a_i(r)/(φ(M)ā_i); its conditional fine-index site is uniform on that fiber. Consequently

    H(R_i) + E log a_i(R_i) = log(φ(M)ā_i),
    E_i ≤ log(C/ā_i) = O_k(L₂),
    E[1/a_i(R_i)] ≤ 1/ā_i.

Only nonempty fibers are sampled. Jensen twice now gives E log(1+θ log(2+1/a_i))≤log(1+θ log(2+1/ā_i))=O_k(1). Since S≪1/(v log v), the loss in (2) is o_k(1). The actual physical vector of differences determines its fine difference class vector Z after fixed coarse offsets are removed. Conditional on all the R_i it also determines the cyclic fine differences D after the known integer carries are removed. Therefore, by the entropy chain and monotonicity under conditioning, its entropy is at least H(Z)+E H(D|R_1,…,R_k). Apply the averaged (2) and (1). The E log a_i terms cancel by the displayed entropy identity. Since log φ(M)+log(1/ρ)=log M, the result is at least

    (k−1)log(N M) + γ∑log ā_i − O_k(1)
      ≥ (k−1)log(Jδ)−O_k(1).

A finite law of entropy h has at least exp(h) support points. The eligible class patterns number ≫_k Q^(k−1) and J≍_k H/Q. This proves claim 1.

## Strictly subquadratic heights

Use H=min(Y(⌊x/2⌋),⌊x^(2−ε)⌋) and w=(H/x)L⁶ as in DistinctLengths.md. The elementary one-dimensional lower linear sieve on each fixed-proportion arm yields ≫_{k,ε} H/log w survivors through w. The whole-row charge summed separately over each arm is at most its global bound; the average remains o(x/L). Markov leaves ≫_{k,ε}H/log w cheap marks in each arm, so every tuple is realizable by the same simultaneous repair. Take N≍_k H containing each arm after translating its origin. Use the Ramaré estimate with B=2 and upper cutoff z=min(w,N^(1/4)), normalizing f_i=(log z)1_(A_i). The proof uses log z in the denominator of its large-sieve envelope; if (2m)^2>z ordinary Parseval suffices since log(2m)≫log z. Here log z≍log w, and a_i is bounded above and below by fixed positive constants by the upper/lower sieves. The correction in (1) is O_{k,ε}(1). Its lower bound is (k−1)log H−O_{k,ε}(1), proving claim 2.


For any fixed B₁>0, claim 2 also holds with the cutoff u=⌊x(1−L^(−B₁))⌋. At H=min(Y(u),x^(2−ε)), use w=(H/x)L^(B₁+6). The same fixed lower-sieve slack persists, while H log w/w=O(x/L^(B₁+5)) and the other terms in the mean charge are polynomial in L because H≥x. Multiplying by any fixed k still leaves o(x/L^(B₁+1)) sites to patch. The PNT with a fixed logarithmic-power error supplies ≍x/L^(B₁+1) fresh primes. This proves C_k(x)^(1/(k−1)) ≫ min(Y(⌊x(1−L^(−B₁))⌋),x^(2−ε)) at every sufficiently large x.

A second proof of the positive-density conclusion uses only an upper sieve on k translates and a mean-square bound for its singular factor. Let h₁=0 and let 0<h₂<…<h_k≤H be distinct offsets. At p≤w the starting site must avoid the ν_p(h) classes obtained by translating the one forbidden row by the k offsets. For p>2k its local Euler factor, relative to (1−1/p)^k, is at most 1+O_k(p^(−2)) unless p divides one of the nonzero h_i−h_j; in the latter case it is at most 1+O_k(1/p). The finitely many smaller primes cost a constant. The fixed-dimensional upper sieve on a start interval of length H, sifting to min(w,H^b) for b=b(k)>0 sufficiently small, therefore bounds the multiplicity by O_k(H/(log w)^k) times ∏_{i<j}T(|h_i−h_j|), where T(n)=∏_{p|n}(1+c_k/p). Indeed each squarefree modulus d has remainder bounded by k^ω(d), and the summed remainders at level H^(1/2) are negligible. Every fixed power of T has bounded mean on [1,H] by its nonnegative divisor expansion. Set T(0)=0 and average over independent offsets 1,…,H; each nonzero absolute difference has probability at most 2/H, including those with h₁ fixed. Hölder over the fixed number of pairs bounds the second moment of the whole product by O_k(1). The number of tuples supplied by k affordable arms is ≫(H/log w)^k, so Cauchy–Schwarz proves ≫H^(k−1) distinct offset vectors. This argument gives the subquadratic conclusion without the Fourier restriction input in claim 1.

## Reproducible finite checks and verification scope

The companion script enumerates all finite-list words of lengths 1–5 at each primorial through 17#. It builds every unit independently by Euclid's algorithm and by lifting the preceding wheel. The 17# row gives 13, 76, 302, 944 and 2,341 distinct finite words. It also enumerates the common-translation collision counts in 216 finite cyclic examples with 52,840 representations and 59,026 ordered collisions, independently comparing the representation histogram with the product of autocorrelations. The capped-product check enumerates 2,560 integer profiles over eight primes and verifies the Bonferroni lower bound exactly, including 1,540 strictly positive right-hand sides. The paper argument for (2) received an independent check of the posterior exclusion sign, CRT conditioning, the common capped submeasure and the deterministic carry. The finite checks do not certify the analytic inequalities. The separate formal source encodes the general finite collision identity; its pinned verification is tracked on the worker.
