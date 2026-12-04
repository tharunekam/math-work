# A strict coefficient gap for shifted sixth energy

Date: 2026-12-04  
Worker: w34 / Erdos241.erdos_241  
Status: written mathematical proof, independently reviewed within the fleet; not yet a Lean theorem.  
Scope: finite sets of distinct real labels, with an application to integer B3 sets. This note does not solve the coefficient-one asymptotic and makes no novelty claim.

## 1. Statement and notation

For a finite integer B3 set A, with repetitions allowed in the defining three-sum uniqueness condition, let m=|A| and
\[
 E_6(t)=\#\{(x_1,x_2,x_3,y_1,y_2,y_3)\in A^6:
 x_1+x_2+x_3-y_1-y_2-y_3=t\}.
\]
The argument below gives, for m>=6 and t!=0,
\[
 E_6(t)<2(1-10^{-4})m(m-1)(m-2)+72m^2-60m
 \le (2-1/5000)m^3+67m^2.
\]
The improvement is in the leading coefficient of this shifted energy bound. No improvement of the best known interval-density constant is asserted here.

The combinatorial matrix argument is separated from its B3 application.

## 2. Abstract signed-packing theorem

Let V have m>=6 elements, with pairwise distinct real labels a_i. Let F be a family of ordered pairs (P,Q), where P,Q are disjoint three-element subsets of V. Assume:

1. Every pair has the same real signed sum:
   \[
   \sum_{i\in P}a_i-\sum_{i\in Q}a_i=t.
   \]
2. For distinct pairs, the signed six-sets P^+ union Q^- intersect in at most two signed coordinates:
   \[
   |P\cap P'|+|Q\cap Q'|\le2.
   \]

Then
\[
 18|F|<(1-10^{-4})m(m-1)(m-2).
\]

A mixed signed triple means a triple of signed coordinates of type ++- or +-- with three distinct underlying elements of V. There are
\[
 C_m=2\binom m2(m-2)=m(m-1)(m-2)
\]
such triples. Each member (P,Q) contains nine of each type, hence eighteen in total. The intersection assumption implies that no mixed triple belongs to two members.

### 2.1. Deficits and removal of bad labels

Write
\[
 \Delta=C_m-18|F|
\]
for the number of uncovered mixed triples. For each underlying element i, let delta_i count uncovered mixed triples incident with either signed coordinate i^+ or i^-. Then
\[
 \sum_i\delta_i=3\Delta.
\]

Suppose for contradiction that Delta<=C_m/10000<=m^3/10000. Declare i bad when delta_i>m^2/10, and let B be the set of bad elements. Then
\[
 |B|\le \frac{3\Delta}{m^2/10}\le\frac{3m}{1000}.
\]
Set U=V\B and n=|U|, so n>=997m/1000. Retain only those members (P,Q) wholly contained in U; call the resulting family F_U. In particular, all retained signed sums still equal t.

For two distinct underlying elements i,j, mixed-triple packing bounds the number of members containing both:

- If i,j are both positive, there are n_pp(i,j)<= (m-2)/3 such members, since each uses three mixed triples containing i^+,j^+, while only m-2 are available.
- The same bound holds when both are negative.
- If i is positive and j negative, there are n_pq(i,j)<= (m-2)/2 members: each uses four mixed triples containing i^+,j^-, while the capacity is 2(m-2).
- The reversed signs have the same bound.

Therefore at most 5(m-2)/3 members contain both underlying elements i,j.

A member containing i covers exactly nine mixed triples incident with i. For i in U, every mixed triple on U newly uncovered by deleting members of F must have belonged to a member containing i and at least one bad element. Thus its new deficit satisfies
\[
 \delta_i^U
 \le\delta_i+9\frac{5(m-2)}3|B|
 \le\frac{m^2}{10}+15m|B|
 \le\frac{29m^2}{200}
 <\frac{n^2}{6}.
\]
This estimate deliberately overcounts removed members; it accounts for all members touching B. Since m>=6 and n>=997m/1000, integrality gives n>=6.

### 2.2. Gram and signed-mean matrices on the retained family

Work entirely on U and drop the superscript U. Put f=|F_U| and, for each member e=(P,Q), define
\[
 v_e=1_P-1_Q,\qquad C=\sum_e v_ev_e^{\mathsf T},\qquad w=\sum_e v_e.
\]
Every v_e has coordinate sum zero and v_e dot a=t.

Split the uncovered degree as delta_i=delta_i^++delta_i^-. The total mixed-triple capacity incident with i with one specified sign is
\[
 \frac32(n-1)(n-2).
\]
A membership of i with that sign covers nine such triples. Consequently
\[
 C_{ii}=\frac{(n-1)(n-2)}3-\frac{\delta_i}{9},
 \qquad
 w_i=\frac{\delta_i^--\delta_i^+}{9}.
\]

For i!=j, write delta_ij^{++}, delta_ij^{--}, delta_ij^{+-}, delta_ij^{-+} for the uncovered mixed triples containing the indicated signed pair. A same-sign pair has capacity n-2 and each member covers three; an opposite-sign pair has capacity 2(n-2) and each member covers four. Hence
\[
 C_{ij}=-\frac{n-2}{3}
 -\frac{\delta_{ij}^{++}+\delta_{ij}^{--}}3
 +\frac{\delta_{ij}^{+-}+\delta_{ij}^{-+}}4.
\]
For each fixed i,
\[
 \sum_{j\ne i}\sum_{\text{four sign choices}}\delta_{ij}=2\delta_i.
\]

Let
\[
 C_0=\frac{n-2}{3}(nI-J),\qquad E=C-C_0.
\]
The absolute row sums of the symmetric matrix E are at most
\[
 \frac{\delta_i}{9}+\frac23\delta_i
 =\frac79\delta_i\le\frac{7n^2}{54}.
\]
Therefore
\[
 |x^{\mathsf T}Ex|\le\frac{7n^2}{54}\|x\|_2^2
\]
for every real vector x. This follows directly from 2|x_i x_j|<=x_i^2+x_j^2, or from the symmetric row-sum norm bound.

Also,
\[
 \Delta_U=\frac13\sum_i\delta_i\le\frac{n^3}{18}.
\]
For n>=6, n(n-1)(n-2)>=5n^3/9. It follows that
\[
 f=\frac{n(n-1)(n-2)-\Delta_U}{18}\ge\frac{n^3}{36}>0.
\]
The bound |w_i|<=delta_i/9<=n^2/54 gives
\[
 \frac{\|w\|_2^2}{f}
 \le\frac{n^5/2916}{n^3/36}
 =\frac{n^2}{81}.
\]

If x is orthogonal to the all-ones vector, then C_0 acts by n(n-2)/3>=2n^2/9. Therefore
\[
 x^{\mathsf T}\left(C-\frac{ww^{\mathsf T}}f\right)x
 \ge
 n^2\left(\frac29-\frac7{54}-\frac1{81}\right)\|x\|_2^2
 =\frac{13}{162}n^2\|x\|_2^2.
\]
Thus the covariance matrix is strictly positive definite on the orthogonal complement of the constants.

On the other hand, take x=a-mean(a)1. This is nonzero because the retained labels are pairwise distinct and n>=6. Since each v_e has coordinate sum zero and v_e dot a=t,
\[
 Cx=t w,\qquad w\mathbin{\cdot}x=f t.
\]
These imply
\[
 x^{\mathsf T}\left(C-\frac{ww^{\mathsf T}}f\right)x=0,
\]
a contradiction. This completes the abstract theorem.

## 3. Why B3 supplies the packing hypothesis

Take F_t to consist of pairs of unordered, internally distinct and mutually disjoint triples P,Q from A satisfying sum(P)-sum(Q)=t.

Suppose two distinct members satisfy
\[
 r+s=|P\cap P'|+|Q\cap Q'|\ge3.
\]
Their common signed sum gives
\[
 \sum P+\sum Q'=\sum P'+\sum Q.
\]
Cancel P cap P' and Q cap Q'. The remaining multisets on the two sides each have cardinality 6-r-s<=3. B3, with padding by an element of A when the cardinality is below three, forces equality of those remaining multisets.

An element of P\P' cannot occur on the opposite side: it belongs neither to P'\P nor to Q\Q', because P and Q are disjoint. Thus P\P' is empty, giving P=P'. B3 then yields Q=Q'. This contradicts distinctness. Hence r+s<=2, as required.

Each member of F_t gives exactly 3! times 3!=36 ordered six-tuples.

## 4. Exceptional ordered representations

The preceding family excludes internal repetitions and common coordinates. Their total contribution is O(m^2), with the following explicit bound.

There are
\[
 m^3-m(m-1)(m-2)=3m^2-2m
\]
ordered positive triples with an internal repetition. For a prescribed positive triple, the required negative sum has at most six ordered representations by B3. These tuples contribute at most 18m^2-12m. Applying the same argument to negative triples gives another 18m^2-12m.

For tuples whose positive and negative triples share a coordinate, choose its position on each side in at most nine ways, and its value in m ways. The remaining four entries satisfy the shifted fourth-energy equation. For t!=0, the standard B3 bounds give
\[
 R_4(t)\le4m-4:
\]
on D\{0} there is equality; off D the signed-uniqueness estimate gives R_4(t)<=2m, which is at most 4m-4 for m>=2. Hence shared-coordinate tuples contribute at most
\[
 9mR_4(t)\le36m^2-36m.
\]
A union bound is sufficient; overcounting causes no problem. The total exceptional contribution is at most 72m^2-60m.

Combining this with the abstract packing theorem gives
\[
\begin{aligned}
 E_6(t)
 &<2(1-10^{-4})m(m-1)(m-2)+72m^2-60m\\
 &=(2-1/5000)m^3+(66+3/5000)m^2-(56+1/2500)m\\
 &\le(2-1/5000)m^3+67m^2.
\end{aligned}
\]

## 5. Scope and remaining work

The abstract theorem uses equality of real signed sums, not congruence. For a finite cyclic group, different representations of a fixed residue may have integer signed sums differing by multiples of the modulus. The covariance argument then has no common constant dot product. No finite-group coefficient improvement is claimed.

The same written argument applies to a finite real B3 set once the elementary cancellation and R4 facts are interpreted over the reals. The intended current application is to the worker's integer B3 problem.

This result is a written finite theorem awaiting Lean formalization. It does not establish E6(t)<=m^3+O(m^2), does not establish the original coefficient-one density claim, and is not asserted to improve White's best interval bound. Further work would need a substantially sharper packing or phase-consistency estimate, or a way to make the present gap constrain the active interval extremizer.
