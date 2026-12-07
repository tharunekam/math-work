# Which sets of pair sums can a finite prefix realize?

Let $h\ge 2$, let $F\subset\mathbb Z$ be a nonempty finite $B_h$ set, and let $S\subset\mathbb Z$ be finite and nonempty. All multiset sums allow repetition. The following equivalence determines whether one can preserve all of $F$ and introduce two separate new sites for each prescribed pair-sum offset.

There exist an integer $C$, and mutually distinct sites $p_s,q_s>\max F$ for $s\in S$, such that their union with $F$ is $B_h$ and $p_s+q_s=C+s$, if and only if the following holds. For every $0\le k\le\lfloor h/2\rfloor$, the map
\[
\operatorname{Sym}^k(S)\times\operatorname{Sym}^{h-2k}(F)\longrightarrow\mathbb Z,\qquad
(U,V)\longmapsto\sum U+\sum V
\]
is injective. Here $\operatorname{Sym}^0$ has the empty multiset as its only member. All new sites can be required to exceed any specified lower cutoff.

For necessity, replace each occurrence of $s$ by the pair $p_s,q_s$. Any equal joint sums become equal sums of exactly $h$ sites after adding $kC$. The new sites are distinct from each other and from $F$, so equality of the multisets recovers both input multisets.

For sufficiency, first translate $F,S$ individually so each starts at zero. Translating the completed row back changes only the allowed common sum $C$. Put $f=\max F$, $s_*=\max S$. Choose an integer $K>h(f+s_*+1)$ and distinct nonnegative $B_h$ labels $b_s\le B$. Let $T>2h(KB+f+s_*+1)$ also exceed the required remote cutoff in the translated coordinates, enlarged if necessary. Define
\[
p_s=T+Kb_s,\qquad q_s=(h+1)T-Kb_s+s .
\]
These are distinct sites beyond $F$. Equality within the second family forces $K(b_s-b_t)=s-t$, and hence $s=t$. The two families lie in disjoint intervals. The required pair sum is $(h+2)T+s$.

In a putative equality of multisets of $h$ sites, the coefficient of $T$ agrees because each lower-order remainder has magnitude bounded by $h(KB+f+s_*+1)<T/2$. Reading that integer in base $h+1$ determines separately the counts of $p$- and $q$-sites on each side. After those terms in $T$ cancel, the low-order remainder is a difference of sums of at most $h$ nonnegative elements of $F\cup S$, with magnitude less than $K$. The signed sums of the $b_s$ therefore agree. Move each negative $b_s$ to the other side. One has an equality of multisets of at most $h$ labels on each side, with the same length. The $B_h$ property of the labels (padding shorter sums if necessary) gives, for every $s$,
\[
\#p_s(\mathrm L)-\#p_s(\mathrm R)=\#q_s(\mathrm L)-\#q_s(\mathrm R).
\]
After canceling common sites, every remaining fresh contribution on either side is a full matched pair. The two sides contain the same number $k$ of these pairs. The remaining old multisets have some common size $t\le h-2k$. Pad both with the same $h-2k-t$ old entries. The assumed injectivity now matches all remaining old terms and matched-pair labels. The original two multisets consequently agree.

An alternative elementary quantitative construction picks independent labels $U_s\in[1,R]$, uses $p_s=T+U_s$ and $q_s=T-U_s+s$, and tags the total number of fresh sites by the remote value of $T$. Every unwanted nonidentity is a nonconstant affine linear equation in the independent $U_s$, or is already excluded by the mixed-sum criterion. There are at most $(|F|+2|S|)^{2h}$ ordered comparisons, plus the pairwise distinctness tests. Each nonconstant equation rules out at most a $1/R$ fraction of the grid. Thus one may take $R=2(|F|+2|S|+1)^{2h}$ and $T=O_h(R+f+s_*+1)$, starting both families beyond the old cutoff. The deterministic construction instead has height $O_h((1+f+s_*)(B+1))$ in the translated coordinates. Standard finite Bose–Chowla $B_h$ labels give $B=O_h(|S|^h)$. Either choice suffices for existence.

For $h=3$ the exact condition is $(F-F)\cap(S-S)=\{0\}$. Thus for a prescribed stride and pattern, it is the intersection of the two difference sets that decides realizability by disjoint remote pairs. For $h=2$ all distinct patterns are allowed. For general $h$, up to an additional common integer dilation of $S$, the criterion is exactly that $S$ be $B_{\lfloor h/2\rfloor}$. Necessity follows from the $k=\lfloor h/2\rfloor$ condition with a fixed old multiset. For sufficiency choose a dilation greater than $h f$. Two equal mixed sums then must have equal old sum and equal undilated $S$-sum separately. Both multisets are recovered by their individual uniqueness.

Successive extensions, starting from any nonempty finite $B_h$ prefix, produce a single infinite $B_h$ row in which every finite integer $B_{\lfloor h/2\rfloor}$ pattern occurs, up to translation and positive dilation, as the sums of disjoint matched pairs beyond arbitrarily late prefixes. Enumerate all patterns infinitely often and increase the cutoff at every stage. To make the whole row globally maximal in the nonnegative integers, before the $j$-th extension append integer $j$ whenever its adjunction preserves $B_h$. An omitted integer then has a permanent finite obstruction. This optional maximal extension contains the designated original set. It can fill previously missing small integers. The remote finite-extension theorem preserves every original site and permits an arbitrary cutoff.

The construction addresses finite matching patterns. The separate critical-diameter constructions in *AllStrideAntipodalCrossPairs.md* give a stronger height guarantee for arithmetic progressions. A full proof of the unrestricted Erdős 41 conclusion is still missing.
