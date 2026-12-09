# Support-stratified weighted occupancy alteration

This strengthens the uniform independent alteration estimator without changing the repeated-fibre model. For every k>r>2, every q>=1, choose rank-r occupancy a independently with probability p_{s(a)}, where s(a) is its number of positive coordinates. Write w(a)=r!/prod a_i!, D(b)={a<=b: |a|=r}, and m(b)=min_{a in D(b)}w(a). Repair every initially uncovered rank-k parent b by adding a cheapest child. The final missing set meets every parent and therefore defines a K_k^r-free equal-fibre blowup. By linearity of expectation and independence its limiting missing density is at most

 B = q^(-r) [sum_a w(a)p_{s(a)} + sum_b m(b) prod_{a in D(b)}(1-p_{s(a)})].

Repeated repairs only decrease the actual cost. Conditional expectation gives a deterministic finite construction for rational p_s, as in the uniform estimator. The uniform choice is a special case.

## Exact simplex recurrence

Take q=r and k=r+1=n. A parent with support s and t singleton coordinates has t deletion children with support s-1 and s-t children with support s. Its cheapest child has weight w(b)h(b)/n, where h(b) is the minimum positive coordinate and w(b)=n!/prod b_i!. Let W_s be the total rank-r word mass on s occupied labels; H_{s,t} the sum of w(b)h(b) over parents with support s and t singletons. Then

 B = [sum_s W_s p_s + (1/n) sum_{s,t} H_{s,t}(1-p_{s-1})^t(1-p_s)^(s-t)] / q^r.

Define T_j(s,v) to count length-v words on s fixed labels, each used at least j times. T_j(0,0)=1, T_j(0,v>0)=0, and T_j(s,v)=sum_{i=j}^v binom(v,i)T_j(s-1,v-i). Choosing occupied labels gives W_s=binom(q,s)T_1(s,r). For t>0, h=1, so choosing singleton labels and their distinct positions yields

 H_{s,t}=binom(q,s)binom(s,t)(n)_t T_2(s-t,n-t).

For t=0 the minimum is >=2; the integer tail-sum identity gives

 H_{s,0}=binom(q,s)[2T_2(s,n)+sum_{j=3}^n T_j(s,n)].

The replay independently enumerates all labelled rank and parent vectors for r=q=3..8, comparing every W_s and H_{s,t} against the recurrence. For large ranks it checks literal probability numerators over denominator 1000. The common exact denominator of B is n*q^r*1000^q; the initial mass and each repair term use the corresponding integer power. All reported lower densities are rounded down at 9 places using BigInt. Discovery used twelve alternating coordinate sweeps with approximate arithmetic, but verification is exact and does not require optimizer correctness. No optimizer/global optimum is claimed.

| r | prior uniform lower /10^9 | stratified lower /10^9 |
|---:|---:|---:|
|14|685665987|692242979|
|16|710178628|715593055|
|20|748186060|752147194|
|24|776503751|779589940|
|32|816227109|818296225|
|40|843002433|844509086|
|50|866464073|867553714|
|64|888861861|889621356|
|100|921091225|921474889|
|128|935030191|935293335|

Joining floor((k-1)/r) equally weighted copies of any rank-r simplex construction, allowing all cross-block r-edges, gives deficit <=B/floor((k-1)/r)^(r-1) for any k>r. This is an improved all-k family for the listed ranks, not an exact solution. The actual large missing sets have not been enumerated; the rigor is the conditional-expectation construction and exact rational bound. No Lean verdict or literature-priority claim.
