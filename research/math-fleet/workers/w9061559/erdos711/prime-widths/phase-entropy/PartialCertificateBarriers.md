# Limits of two- and three-hit direction compression for dense primes

This note isolates a deterministic obstruction to using the necessary partial-certificate condition in PartialDirectionCertificates.md as a sufficient exclusion test for full prime pools. It does not construct a Hall counterexample.

For any fixed integer r>=2 and P>=2, take B=ceil((2P+1)^(1/r)). Every d in (P,2P] has a base-B representation d=sum_{i=0}^{r-1} v_i B^i, 0<=v_i<B. Put
    a_d=-sum_{i=0}^{r-1} i v_i B^i.
Then for each j=0,...,r-1,
    a_d+j d=sum_{i!=j}(j-i) v_i B^i.
Let A_j consist of these sums over all allowed choices of the r-1 digits other than j, and A=union_j A_j. Every direction d has r consecutive progression points in A, and
    |A|<=r B^(r-1)=O_r(P^(1-1/r)).
Moreover |a_d+j d|<= (r-1)(B^r-1)=O_r(P). Thus the construction is within a common O_r(P) window (translate it to nonnegative sites if desired). It works for the entire integer direction band, so in particular for every prime in it. For the prime subset it is even compatible with a single global offset: impose M=-a_d mod d separately for every prime d, by CRT. A common translation of A and all starts merely changes M by the opposite translation.

For a k-term row with k>=r, these first r sites can be embedded in a row of length k contained in a common window of O_r(P)+2Pk slots. This is a certificate for those rows, not an assertion about the size of their full union.

For comparison, a generalization of the partial-certificate sampling lemma to r hits is as follows. For k>=4r and a g-row family with s<qg, sample with probability 4r/k. With B_bad the number of rows with fewer than r hits, the usual binomial Chernoff bound gives Pr(Bin(k,4r/k)<r)<=exp(-9r/8)<1/4 for r>=2. Hence E[k|T|+16rq B_bad]<8rqg. Some sample has at most floor(8rqg/k) sites and covers at least ceil(g/2) rows at r or more sites. (For k=4r the bad probability is zero.) No independence between rows is assumed.

Now take all primes in (P,2P], g asymp P/log P, q=1, and k=ceil(P^(1/3-delta)) for any fixed 0<delta<1/3. The necessary compressed-site budget is of order P^(2/3+delta)/log P. At r=2 and r=3 the explicit A above fits that budget for sufficiently large P and realizes even every direction, not merely half. Reduction modulo Q=4P(k-1)+1 preserves each pairwise difference within its r points for k>=r; it cannot increase the support size. Thus a deterministic proof of a strict polynomial improvement over the cube-root threshold cannot rely only on excluding small supports that exhibit two or three positions per row, even if it insists that these positions be consecutive and that the prime phases arise from one global offset.

This is an obstruction to the particular certificate method, not a lower bound for k-term arithmetic Kakeya or for Erdos 711. Four or more hits, information on their index separation, and constraints tying the sampled points to the unsampled portion of the rows are not addressed by this argument. The digit-plane construction is elementary and no historical novelty claim is made. The new deduction is its quantitative comparison to the partial-certificate budget in the present worker program.

Status: written mathematical argument; exact finite construction audit separate; no Lean/stock verdict.
