# Exact sum and difference constraints modulo three

Let T be any finite set of k integers, with nᵢ elements in residue class i modulo 3. Write Sⱼ for the total number of ordered sum representations at targets congruent to j modulo 3. Let D=k+2∑dₕ, summing over the positive differences divisible by 3. Thus D counts equal-residue ordered pairs, including the diagonal.

For each i, writing subscripts modulo three,

$$S_{2i}=n_i^2+2n_{i+1}n_{i-1},\qquad D=n_0^2+n_1^2+n_2^2.$$

Therefore

$$S_{2i}+D=2n_i^2+(k-n_i)^2,\qquad 3(S_{2i}+D)-2k^2=(3n_i-k)^2.$$

All three expressions on the left are exact integer squares and their indicated signed square roots sum to zero. Equivalently the folded representation vectors obey the ordinary energy identity on the cyclic group of order three, which simplifies to

$$2\sum_{j=0}^2 S_j^2=2D^2+(k^2-D)^2.$$

Indeed the counts of ordered differences of each of the other residues are equal, and both are (k²−D)/2. The cyclic additive-energy identity counts the same ordered quadruples from their equal sums and their equal differences.

For every integer q, apply (nᵢ−q)(nᵢ−q−1)≥0 to obtain an integer linear row

$$[3(2q+1)-2k]n_i-S_{2i}-D\le 3q(q+1)-k^2.$$

Joint support-function rows retain the arithmetic coupling between all three classes. For arbitrary integer vectors a,b of length three and integer g, maximize a·n+b·S+gD over the nonnegative triples n summing to k, substituting the explicit formulas above. Then a·n(T)+b·S(T)+gD(T) is at most that integer maximum. At k=52 the maximization uses 1,431 triples. Every input and bound is an integer. This is the complete family of linear inequalities for unrestricted spatially unlabelled three-class occupancies at that cardinality. The finite spatial model uses these inequalities as necessary conditions. If particular occupancies have independently proved envelopes, the maximization can be restricted accordingly.

ModThree.py implements the support-function row on the membership, sum-representation, and positive-difference columns used by exact.py. The accompanying replay enumerates all 4,096 subsets of [0,11] and computes each class mass from the underlying pairs. Neither coverage nor a multiplicity bound enters these identities.
