# One-half overlap rigidity at the greedy growth exponent for every B_h

For every h≥2, every finite B_h prefix of nonnegative integers extends to an infinite B_h sequence A with a_k=O(k^(2h−1)) and the following property. Whenever X is B_h and liminf_N |X∩{a₁,...,a_N}|/N>1/2, one has X⊆A. Hence A is maximal and A(Y) ≳ Y^(1/(2h−1)) at every sufficiently large Y. At h=3 the lower exponent is 1/5.

## A bounded number of bad parameters

Given any finite nonempty B_h set S, n∉S and u>0, try both x=n+(h−1)u and y=n+hu. At most 2|S| parameters make either site equal an old site. For any other failure, take two different equal-sum h-multisets and cancel common copies of the new sites. Let α,β be their signed remaining multiplicities of x,y. They cannot both vanish, because equal-length old subsums are unique by padding to h. The coefficient of u is l=(h−1)α+hβ. If l=0, coprimality and |α|,|β|≤h imply (α,β)=±(h,−(h−1)). The equality then has h copies of x versus h−1 copies of y and a single old site f. It forces f=n, impossible. Thus l≠0. Now l u is a signed sum of at most 2h−1 old sites minus (α+β)n. Fixing the signs, multiplicities and old sites determines at most one integer u. There are O_h((1+|S|)^(2h−1)) such parameters, even if the failures were first witnessed against various smaller sets contained in S.

## The parameter scan and all-rank estimate

Start a batch at rank N and height V, with n≤V a missing target. Scan u consecutively above (V−n)/(h−1), adding both sites whenever the union remains B_h and both are new. The pairs stay beyond the original prefix, but successive pairs may interleave within the new batch. For the first j accepted parameters set S to the original row plus all 2j new sites. Every intervening rejection is charged by the preceding count for S. Each acceptance exists since a fixed finite old set excludes only finitely many parameters. The j-th parameter therefore satisfies
```
u_j ≤ (V−n)/(h−1) + 1+j+C_h(1+N+2j)^(2h−1).
```
All its predecessors and both corresponding sites are at most 2V+C'_h(1+N+2j)^(2h−1).

Schedule every missing nonnegative integer infinitely often, for example by enumerating successive initial segments and using a permanently skipped integer as fallback for a taken target. A finite preliminary extension supplies a permanent skipped integer, sufficient rank, and height exceeding the scheduled index. Add at least N² pairs per batch. For N' the next endpoint rank, V'≤2V+C'_h(1+N')^(2h−1) and N'≥2N. Geometric induction bounds V'/N'^(2h−1) uniformly because 2(N/N')^(2h−1)≤1/4. For intermediate rank N+i the first ceil(i/2) parameters already give i sites below 2V+O_h((1+N+i)^(2h−1)). Sorting the batch preserves the previous prefix.

At each batch targeting n, every B_h competitor containing n keeps at most one site of each pair since h x=(h−1)y+n has distinct multisets. Along those batches its relative overlap is at most (N+j)/(N+2j)→1/2. This proves containment and the claimed growth estimate. The half-threshold and the growth exponent here are sufficient bounds.
