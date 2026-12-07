# Sharp translated signed incidence windows

For an ordinary $B_3$ set of nonnegative integers, put $D=(A-A)\cap\mathbb N_{>0}$. At any nonnegative integer offset $q$ and width $R$, the signed-label ledger bounds the number of pairs $(a,d)$ with $a\in A$, $d\in D$ and $q<d-a\le q+R$ by $2R$. Every prescribed interval has a finite example attaining equality. Its largest site can be taken at most $q+R+24(3R)^5$. The same example extends to an infinite ordinary $B_3$ set preserving every one of these incidences.

For width zero the assertion is immediate. For positive width prescribe the distinct labels $t_i=q+i$ for $1\le i\le R$. Introduce independent variables $U_i,V_i$ and the additional sites $W_i=U_i+V_i+t_i$. We seek integer values that make the $3R$ formal site symbols an ordinary $B_3$ row.

Consider the difference of the sums of two distinct formal triple multisets. If every variable coefficient vanishes, write $z_i$ for the change in multiplicity of $W_i$ from one side to the other. The changes for $U_i,V_i$ are both $-z_i$. Equal triple lengths imply $\sum_i z_i=0$. If any change is nonzero, the total positive change of site multiplicities is $3\sum_i\max(z_i,0)$, at most three. Exactly one index must have change $+1$ and one other index change $-1$. The scalar difference of the two sides is then $t_i-t_j\ne0$. Thus no difference of distinct triple multisets is identically zero.

Each remaining difference is an affine linear form with a nonzero variable coefficient. Order the $2R$ variables, and assign each form to the last variable having a nonzero coefficient in that form. For each variable there are at most $12(3R)^5$ relevant forms. In two ordered triples at least one of the six slots must be its own low symbol or the corresponding high symbol, leaving at most $(3R)^5$ assignments of the other slots. Once earlier variables have been chosen, each assigned form forbids at most one integer value. The range $\{0,\ldots,12(3R)^5\}$ contains a permitted value at every step. This proves the asserted diameter bound. It also makes the $3R$ sites distinct, since a site coincidence gives an equal pair of distinct padded triples.

For each $i$, both $(U_i,W_i-V_i)$ and $(V_i,W_i-U_i)$ contribute at $t_i$. Conversely, a positive label $b-a-c$ uniquely determines the high site and the unordered low pair. In an equality $b+a'+c'=b'+a+c$, uniqueness of three-term multisets forces $b=b'$ because $b>a,c$. The low pairs then agree. Consequently these are precisely the two anchor choices for every label in the interval. Further single sites may be adjoined arbitrarily far away by avoiding the finitely many equal-triple obstructions at each step. The same uniqueness argument preserves the two anchor choices in the infinite union.

## Exact prescribed types at higher order

At every $h\ge3$, the construction programs any prescribed finite set of distinct positive labels $t_i$ and any partition of $h-1$ for each label. For the partition $(m_{i1},\ldots,m_{is_i})$, use independent low symbols $U_{ij}$ and the high symbol
\[
W_i=t_i+\sum_{j=1}^{s_i}m_{ij}U_{ij}.
\]
Write $N$ for the total number of formal site symbols, so that $N\le hR$ for $R$ labels. Any identically variable-free equal-length $h$-sum difference would have changes $-m_{ij}z_i$ on the low symbols and $z_i$ on each high symbol. As $h-1\ge2$, equal lengths force $\sum_i z_i=0$. Its positive multiplicity is $h\sum_i\max(z_i,0)$, at most $h$. As before, distinct multisets force $t_i-t_j\ne0$. At most $4hN^{2h-1}$ forms involve a specified variable, as only two symbols use it. Thus all low sites can be chosen in $[0,4hN^{2h-1}]$, and the largest site is at most
\[
\max_i t_i+(h-1)4hN^{2h-1}.
\]
The high site and low multiset are unique at each prescribed positive label. Its number of ordered low tuples is exactly $(h-1)!/\prod_jm_{ij}!$. This finite diameter estimate complements the infinite programming result in **ProgrammablePositiveSignedTypes.md**.

## Finite checks

The companion script constructs five finite ordinary rows and independently enumerates every unordered triple sum, every positive difference, and all eligible anchors at each prescribed label. At $q=1\,000\,000\,007$ and $R=20$, the 60-site row has 37,820 distinct unordered triple sums and exactly 40 incidences in the translated window. The examples are in **receipts/translated-ledger-sharpness-native.json**. They check specific instances of the finite construction. The general bound above follows from the linear-form argument.
