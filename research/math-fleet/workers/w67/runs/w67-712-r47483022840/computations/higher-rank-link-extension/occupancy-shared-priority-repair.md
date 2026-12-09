# Shared-priority repair for simplex occupancy alteration

For all q>=1 and r>=3 take k=r+1. Independently select rank-r occupancies with probability p_s depending on support s. Give every rank-r occupancy an independent uniform [0,1] priority, independent of selection. For each initially uncovered parent with at least one singleton, add the lowest-priority singleton-deletion child. For parents with no singleton add a cheapest deletion child. All repairs are calculated against the *initial* set and unioned. A singleton deletion minimizes multinomial weight, so the procedure is a valid missing-pattern cover. Conditional on the initial selection and priority order this is a finite deterministic construction; averaging guarantees an outcome with cost at most the expectation.

Fix a rank-r child a of support s and t singleton coordinates. A singleton-deletion repair can add a only from one of the m=q-s parents b=a+e_i for absent labels i. For distinct absent labels i,j the two deletion families intersect exactly at a (a common child must be coordinatewise <= min(b_i,b_j)=a, and have the same total r). Hence, conditional on a being unselected and having priority x, all these repair events are independent. Each parent has t other singleton deletions of support s, and s-t other deletions of support s+1. The probability it repairs to a is v(1-x)^t, where v=(1-p_s)^t(1-p_{s+1})^(s-t). Thus the probability that a is selected or repaired by at least one singleton parent is
```
p_s+(1-p_s)*F(m,t,v)
F(m,t,v) = integral_0^1 [1-(1-v*y^t)^m] dy
         = sum_{j=1}^m (-1)^(j+1) C(m,j)*v^j/(tj+1).
```
The no-singleton parent contribution is bounded by the previous union sum H_s*(1-p_s)^s/n, where n=r+1 and H_s is the sum of w(b)*min_positive(b) over no-singleton parents of support s. Writing W_st for rank-r word mass with support s and t singletons, the total missing density is at most
```
q^-r [sum_st W_st*(p_s+(1-p_s)*F(q-s,t,v)) + sum_s H_s*(1-p_s)^s/n].
```
This is valid for all q, in particular q=r. Independent uniform tie choices give the same expression with F replaced by 1-(1-v/(t+1))^m. Shared priorities improve it by concavity of z -> 1-(1-z)^m, since the mean of v*y^t is v/(t+1). The earlier union estimate is at least the independent tie estimate (union bound).

For exact efficient evaluation split y into L equal intervals. By concavity the integral is at most the mean of 1-(1-u_l)^m over l=0..L-1, with u_l=v*((l+1)^(t+1)-l^(t+1))/((t+1)*L^t). L=1 is the independent estimate. The replay uses L=8, exact BigInt arithmetic, rounding u upward to a multiple of 10^-30, survival powers downward, and final repair contribution upward. All direction choices are conservative, including the no-singleton term. The lower density is rounded down at 9 decimals. The previous probability vectors are reused, with no optimizer needed.

W_st=C(q,s)C(s,t)(r)_t T_2(s-t,r-t) and H_s=C(q,s)[2T_2(s,n)+sum_{j=3}^n T_j(s,n)], with T_j defined as in the previous support-stratified proof. Independent labelled enumeration for q=r=3..8 checks all coefficients and disjoint noncentral deletion families.

|r|previous lower /10^9|independent tie /10^9|shared priority /10^9|
|---:|---:|---:|---:|
|14|692242979|696831267|702691186|
|16|715593055|719216296|724876109|
|20|752147194|754562058|759692540|
|24|779589940|781309954|785887373|
|32|818296225|819306434|822955332|
|40|844509086|845177294|848109568|
|50|867553714|867991480|870236001|
|64|889621356|889895098|891489034|
|100|921474889|921591885|922359597|
|128|935293335|935364695|935845156|

Joining floor((k-1)/r) equally weighted copies gives missing density at most the simplex deficit divided by floor((k-1)/r)^(r-1) for every k>r. This is a constructive lower bound only, not an exact solution. No Lean verdict, global optimality, or literature priority claim. Large explicit missing sets were not enumerated.
