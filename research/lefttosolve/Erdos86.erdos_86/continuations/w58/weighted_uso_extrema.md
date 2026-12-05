# Exact directional optimization for unique sink orientations

On \(Q_n\), \(n\ge1\), encode a spanning edge set by orienting its retained edges from even to odd and all others from odd to even. The unique sink class consists of the graphs for which every face has one sink. Put \(m_i=2p_i-1\) for the retained fraction \(p_i\) in direction \(i\). For **every** \(a\in\mathbb R^n\),
\[
 \max_{H\ {\rm in\ the\ unique\ sink\ class}}\sum_i a_i m_i(H)
 =2^{-n}\sum_{y\in\{0,1\}^n}\left|\sum_i a_i(2y_i-1)\right|.
\]
Choosing all weights equal recovers the exact finite extremum in *sharp_uso_density.md*. The proof below also supplies a single construction in every dimension. Its class is contained in the covered square-free cube graphs. The unrestricted square-free root does not assume unique sinks.

Let \(O(x)\) be the vector of outgoing indicators. An outmap has the unique sink property exactly when any two distinct vertices differ on some coordinate where the two outputs also differ. Call this the separation property. On any face it makes the projected outmap a bijection, and it is preserved by inversion of a global bijection and by translations of inputs. The converse follows by counting unique sinks on each collection of subfaces, which forces the projected output to be uniform. [Szabó and Welzl](https://page.mi.fu-berlin.de/szabo/PDF/uso.pdf)

Use uniform \(y=O(x)\). The retained signed indicator in direction \(i\) is \(2y_i-1\) times \((-1)^{|x|}\). The displayed expression is therefore an upper bound. We will construct a separating bijection \(F\) whose parity \(|F(y)|\bmod2\) equals the indicator of \(\sum a_i(2y_i-1)>0\). Taking \(O(x)=F^{-1}(x\mathbin{\rm xor} e_1)\) then attains the bound.

## Weighted folds

First assume \(\sum_i\epsilon_i a_i\ne0\) for all sign choices \(\epsilon_i\in\{-1,1\}\). Put \(s_i=(-1)^{y_i}\), \(\Delta(y)=\sum_i s_i a_i\), and arrange the indices in any fixed cyclic order. Consider a real state updated backwards around the circle. Input bit \(y_i\) prescribes the fold
\[
              z_i=a_i+s_i|z_{i+1}|.
\]
Away from \(z_{i+1}=0\), this selects exactly one of \(T_i(z)=a_i+z\) and \(R_i(z)=a_i-z\). The output bit \(F_i\) records whether \(R_i\) was selected.

If the radius before any update exceeds \(\sum|a_i|+\max |a_i|\) initially, intermediate radii during that lap stay large enough for the output sign at each site to be \(s_i\). Each radius changes by \(s_i a_i\) and the full-lap radius change is \(\Delta(y)\). Thus for its full-lap map \(L_y\) and large \(R\), both \(L_y(R)\) and \(L_y(-R)\) have modulus \(R+\Delta(y)\) and the sign of the last frozen update.

If \(\Delta(y)<0\), continuity and \(L_y(-R)>-R\), \(L_y(R)<R\) give a fixed point. A periodic orbit cannot meet zero: going once around from zero along its affine branches gives a signed sum of the \(a_i\), which cannot be zero. A trajectory consequently selects \(T_i\) or \(R_i\) unambiguously everywhere. Its number of reflections must be odd, since an even number would make its full affine composition a translation by a nonzero signed sum. The positive separation argument below also proves uniqueness of this finite periodic trajectory.

If \(\Delta(y)>0\), begin with a sufficiently large radius and the appropriate sign for the preceding lap. Iteration increases the radius each lap. The selected affine branch is a reflection precisely when \(s_i\ne s_{i+1}\), giving \(F_i=y_i\mathbin{\rm xor}y_{i+1}\) and even total output parity. Every original fold and every selected branch is nonexpansive. A full-lap map with this escaping orbit can have no finite fixed point, since the distance from any such point bounds the iterates of every starting point. This defines \(F\) with the required parity.

## Separation

Suppose two distinct inputs violate separation. At a coordinate where they differ, prescribe their common output bit (select the affine update \(T_i\) or \(R_i\)). At the other coordinates prescribe their common input bit (select the fold \(a_i\pm|z|\)). Both associated trajectories follow these same mixed prescriptions.

If both trajectories are finite and periodic, they have constant mutual distance all around the circle by nonexpansiveness. If that distance is positive, a folded step cannot take inputs of opposite signs, because \(||u|-|v||<|u-v|\) for nonzero \(u,v\) of opposite signs. At each step both states then use the same affine branch. Their full-lap composition fixes two different points. This is impossible: a reflection has only one fixed point and a translation has nonzero signed-sum offset. Thus the trajectories coincide. The state never reaches zero, so on a prescribed-output step the branch and current state recover the input bit uniquely. On the remaining steps the input bit is given, forcing equality of the two words. The same fixed-point argument with every bit frozen proves the uniqueness used in defining the map.

A finite periodic trajectory excludes an escaping one under the mixed full-lap map. If both are escaping, their output bits are the cyclic successive differences. Common output at any differing coordinate forces difference at its successor; hence the words are complements. Their drifts have opposite signs, excluding two escaping trajectories. This proves separation, hence the construction.

Remove the no-tie assumption by perturbing \(a\) off the finitely many signed-sum hyperplanes, without changing any nonzero sign of \(\sum_i a_i(2y_i-1)\). The resulting orientation still attains the upper bound for the original \(a\), since tied patterns contribute zero.

In particular, the convex hull of the finite set of achievable signed directional means is the zonotope
\[
 2^{-n}\sum_{y\in\{0,1\}^n}[-v(y),v(y)],\qquad v_i(y)=2y_i-1.
\]
Both convex bodies have the displayed support function in every direction. The construction realizes every generic homogeneous linear threshold function as the parity of a separating bijection on the Boolean cube. It also characterizes the equality cases for a price vector: vertices must have parity that agrees, up to the fixed choice of sign, with the weighted sum of their outgoing signs at every nontie.


## Explicit edge rule and a second proof by face contraction

Here is a direct construction requiring only signed finite sums to decide an edge. Put \(z_i=(-1)^{x_i}\), indices cyclically, and assume first that the weights have no signed cancellation. Retain the edge of axis \(i\) exactly when
\[
 W_i(z)=a_i+\sum_{h=1}^{n-1}a_{i-h}\prod_{d=1}^{h}z_{i-d}>0 .
\]
The expression is independent of \(z_i\), nonzero, and applies to signed as well as positive real weights. The \(n-1\) cumulative products in a fixed row form independent uniform signs: successive quotients recover the original transverse signs. Hence its mean sign is \(\mathbb E\,\operatorname{sgn}(a_i+\sum_{j\ne i}a_j\xi_j)\). This equals \(\mathbb E[\xi_i\,\operatorname{sgn}(\sum_j a_j\xi_j)]\), since the signs \(\xi_i\xi_j\) for \(j\ne i\) again have the uniform product law. Summing with the weights obtains the sharp support function directly.

Fix a nonempty free set \(S\), in cyclic order. For each free axis \(i\) let \(j\) be its preceding free axis. Form \(A_i\) by taking the initial terms in \(W_i\) from axes in the arc \((j,i]\), with their original fixed-sign coefficients. Let \(b_j\) be the product of the fixed \(z\)'s strictly between \(j\) and \(i\). When \(S\) is a singleton the single arc is the whole circle. Grouping the terms of each \(W_i\) by arcs gives exactly the same expression on \(S\), with effective weights \(A_i\) and free inputs \(z'_j=b_jz_j\). The effective weights admit no signed cancellation: a signed sum of the \(A_i\)'s is a signed sum of all original weights on disjoint arcs. Also \(\prod_{j\in S}z'_j=\prod_j z_j\), so the outgoing signs on the face are exactly the retained signs multiplied by the parity in the reduced coordinates. Thus the sink count on any face is the sink count on a full cube with new generic weights.

It remains to count full-cube sinks. Put \(P=\prod_i z_i\). The cyclic formula gives
\[
 W_i=(1-P)a_i+z_{i-1}W_{i-1}.
\]
A sink with \(P=+1\) has all \(W_i<0\). The recurrence forces all \(z_i=+1\); this yields one such sink precisely when \(A=\sum_i a_i<0\). A sink with \(P=-1\) must have all \(W_i>0\). Reading backwards around the circle it obeys \(W_{i-1}=|W_i-2a_i|\). A full lap of these folds is nonexpansive, takes nonnegative values, and sends sufficiently large \(R\) to \(R-2A\). If \(A<0\), a large point moves strictly away from any putative fixed point, which is impossible. If \(A>0\), continuity gives a fixed point between zero and a sufficiently large \(R\). Its orbit never meets zero, since unrolling such a lap from zero would give a zero signed sum of all \(2a_i\). There is only one such fixed point. Two distinct periodic trajectories would have constant distance. Each fold would then agree with one common affine isometry on their interval. The full composition would fix both points, whereas it is a reflection or a translation by a nonzero signed sum. Along the fixed orbit define \(z_{i-1}=\operatorname{sgn}(W_i-2a_i)\), which is well-defined because the preceding state is positive. Their product is negative: product \(+1\) would again produce a nonzero translation fixing the orbit. Unrolling the resulting linear recurrence identifies these positive states with the displayed finite sums \(W_i\). There is precisely one sink. The zero-dimensional face is a single vertex.

The construction also has an additional local property. On a square with free axes \(i,j\), the two effective weights are \(A,B\), and the score pairs are \(A\pm B\) for axis \(i\) and \(B\pm A\) for axis \(j\). Since \(|A|\ne|B|\), exactly one direction changes sign across the square. Every square therefore has **one or three** retained edges. Every exposed directional optimum above can be attained simultaneously in the global unique sink class and in the fully frustrated signing class. The one- or three-edge condition alone can admit higher densities, as discussed in *covered_square_prices.md*.


There is also a simple switching interpretation. At an even vertex \(P=1\), the prefix signs \(v_i=\prod_{\ell=0}^{i-1}z_\ell\) encode a uniform antipodal pair \(\{v,-v\}\) as the vertex varies. The formula reduces to \(W_i=v_i\sum_j a_jv_j\). More generally select either of the two opposite sign vectors at each even vertex independently as its retained star; this determines every undirected edge. Each geometric square has odd retention irrespective of those choices. At its two even corners, the product \(v_i v_j\) of the two relevant prefix signs has opposite values, since the corners differ in bits \(i,j\) and the cyclic arc between them contains exactly one of these flips. This identity survives an arbitrary common sign change of the star. Consequently the face has one or three retained edges.

On this entire one-shore switching family the optimum is the same directional support function, even without imposing global unique sinks. At each even vertex the optimum is obtained by choosing the sign of \(\sum a_jv_j\), and the score loss from any other selection is exactly twice the uniform average of \(|\sum_j a_jv_j|\) over the even vertices choosing the wrong sign, with the average taken over all even vertices and the indicator of wrong choice included. Thus for generic weights the displayed graph is the unique maximizer within this fixed switching family. Choosing the star independently on the even shore is essential to this assertion; the larger fully frustrated switching class also allows independent switches on the odd shore.
