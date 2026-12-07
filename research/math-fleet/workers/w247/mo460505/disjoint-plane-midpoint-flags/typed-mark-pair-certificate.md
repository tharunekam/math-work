# The local line type at a marked intersection

Assume all physical planes are cyclic. Write \(q={\mathbb E}_L t_L^2\) and use \(B,\ell=2926\) as in the [elementary mixed-pair bound](mixed-pasch-pairs.md). Keeping the local type of each root line in the [marked-pair count](pasch-mark-pair-marginals.md) proves
\[
          146B\ \ge\ 858\sum_L t_L^2-61113\ell .
\]
Hence if there are no twice-signed quadrangles then \(q\le1567/22\), or \(\operatorname{Var}(t_L)\le1275/44\). The certificate uses 42 integer coefficients, 2,925 point profiles and 112 legal four-line Pasch profiles.

## Five states for a marked incidence

For \(p\in L\subset S,\ z\notin S\), take \(Q=\langle z,L\rangle\) and \(x=pz\). Record whether \(x\) has low or high Pasch degree *in \(Q\)*. Also record whether \(L\)'s mark is at \(p\) (P), elsewhere (O), or absent (U). A high root line cannot give a P mark. In order the five states are LP, LO, LU, HO, HU. The 13 groups of five lines at \(p,z\) from the previous count contribute
\[
 u=(2,1,2,0,0)\quad\text{if \(x\) is low in its group},\qquad
 v=(0,0,0,3,2)\quad\text{if \(x\) is high}.
\]
A second set of margins fixes \(L\subset Q\) instead. Tally the three endpoints of \(L\) for its ten roots in \(Q\setminus L\). The five states have counts
\[
 U=(3,0,9,6,12)\quad\text{for a low \(L\) in \(Q\)},\qquad
 V=(9,6,3,12,0)\quad\text{for a high \(L\) in \(Q\)} .
\]
The [checker](typed-mark-pair-certificate.cjs) verifies the latter distributions in the cyclic table. The first distributions were verified in the [pair-marginal source](pasch-mark-pair-marginals.cjs).

At a uniform point \(p\) of a uniform exterior pair \((S,z)\), consider the six lines of \(S\) through \(p\). On average the five state counts over those lines *high in \(S\)* form
\[
 \{(q-13/2)V+(169/2-q)U\}/780.
\]
For the low lines in \(S\), interchange \(U,V\). Indeed the number of choices of distinct planes \(S,Q\) on a physical line, with either prescribed pair of identical types, averages \(q-13/2\); the number for either prescribed pair of different types averages \(169/2-q\). There are \(780\ell\) point-rooted exterior-plane choices.

The fifteen unordered state-pair margins at the point follow from the same groups of five. At a fixed \(p,z\) put \(n=(13-t_x)u+t_xv\). For each pair of distinct state indices use \(F(n)=n_in_j\); for a repeated index use \(F(n)=\binom{n_i}{2}\). The mean count per uniform point of \((S,z)\) is
\[
 \tfrac1{130}{\mathbb E}_x [F(n)-(13-t_x)F(u)-t_xF(v)].
\]
This is affine in \(q\) since \({\mathbb E}t_x=13/2\).

## Finite compatibility certificate

At each point of a cyclic plane, all three intersecting pairs of high lines belong to Pasches. The high-low pairs that belong to Pasches form a perfect matching between the three high and three low lines. Two low lines share no Pasch. The explicit model verifies all three statements and uniqueness of the relevant Pasch. A point profile is therefore a multiset of three ordered pairs (high line's state, its matched low line's state). There are \(\binom{27}{3}=2925\) possibilities.

Forget the high/low *root* type of a state and keep P,O,U. At a point, count six unordered HH state-pair possibilities on its three HH pairs and nine ordered HL possibilities on its three matched HL pairs. Inside a Pasch count these same 15 possibilities on its six intersecting pairs, evaluating both marks at their intersection. In the uniform point and uniform Pasch views their mean count vectors agree: every pair being counted belongs to exactly one point and one Pasch, and the cyclic plane has thirteen of each.

Use the following columns, with the full arrays and indexing in the checker.

* A point column has two initial entries \((1,0)\), then its ten single counts, fifteen pair counts, and fifteen compatibility counts.
* A Pasch column has first entries \((0,1)\), zero single and pair counts, and the **negatives** of its fifteen compatibility counts. Four marks each have four choices. The 112 admissible choices satisfy the physical no-three rule; let \(d\) be the indicator of a second complete signing.

For the integer row \(Y\) in the source, every point score is at most zero and every Pasch score is at most \(1460d\). The [full output](typed-mark-pair-certificate.json) gives the attained local maxima. The sum of the two mean columns has normalizations \((1,1)\), the fixed affine margins above, and fifteen zero compatibility entries. Its scalar product with \(Y\) is exactly \(22q-1567\). The checker clears all denominators by 1,560 and checks this affine identity at zero and one. Consequently
\[
 22q-1567\le1460\,{\mathbb E}d .
\]
Each of the \(60\ell\) exterior pairs has 13 Pasches, and a twice-signed quadrangle is counted by two of them. Thus \({\mathbb E}d=B/(390\ell)\), proving the inequality. Every verification step uses finite enumeration or integer arithmetic.
