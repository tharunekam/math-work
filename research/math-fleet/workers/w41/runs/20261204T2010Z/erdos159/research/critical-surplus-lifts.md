# Critical edges in residuals: exact surplus and primary-score restriction

Hand proof; no Lean claim. This avoids assuming the zero-support residual of an alpha-critical graph is alpha-critical.

Let I be maximum independent in G, |I|=a, J subset I, j=|J|, U=V minus N[J], z=a-j=alpha(G[U]), and W=V minus (J union U). Every vertex of W meets J, and W is outside I. For each independent B subset W, put R=N(B) intersect J, k=|B|, s=|R|, h=k-s (signed integer), and U_B=U minus N(B). Joining B, J minus R, and any independent set of U_B gives
alpha(U_B)<=z-h.                                                   (1)
In particular z-h>=0. Call B tight if equality holds.

## Exact localization

Suppose e=xy lies in G[U] and is alpha-critical in G. Choose any critical witness F of size a+1 with sole edge xy. Set B=F intersect W. Then F intersect J=J minus R: containment is immediate, and any omitted root not hit by B could be added to F and one endpoint of xy deleted, giving an independent (a+1)-set. Thus F intersect U has size z+1-h and lies in U_B, with sole edge xy. Deleting an endpoint and applying (1) proves
B is tight, h>=0, and xy is alpha-critical in G[U_B].              (2)
Here h>=0 follows from alpha(U_B)<=alpha(U)=z. Conversely every tight independent B and critical edge xy of G[U_B] lifts to a global witness by adjoining B and J minus R. This is a full equivalence, with no C4 assumption.

In particular a globally critical residual edge is locally critical in U iff it has a global witness with h=0. (If locally critical use B empty; if h=0 the lifted residual witness has size z+1.) If locally noncritical, EVERY global witness has k>s>=1. It contains a mixed vertex relative to J and I minus J: otherwise B with J minus R and I minus J contradicts maximum cardinality. For every maximum K of U, at least h members of K meet B, since K minus N(B) lies in U_B. More strongly, B can be matched into R union K with each matched root adjacent to its vertex: apply Hall's theorem to B against J union K, using maximum-cardinality exchange for every subset of B. Since only s matched roots can lie in R, at least h distinct vertices of B match into distinct members of K. This is a simultaneous restriction for EVERY residual maximum, not just one selected maximum.

Example showing the necessity of surplus in the general statement: path 0-1-2-3-4-5, I={1,3,5}, J={1}, U={3,4,5}. Edge 45 is globally critical (witness {0,2,4,5}), but not locally critical in the residual P3; B={0,2}, s=1,h=1, U_B={4,5}. This is not a high-minimum-degree or all-critical example, and I need not be primary-optimal.

## Private-optimal restriction on every tight lift

Now choose I maximum maximizing the number rho of roots with a private neighbor, and J precisely those roots. Fix representative p_v for each v in J. For any tight B and maximum K of U_B, M=(J minus R) union B union K is a global maximum. Let L_B be the set of b in B for which some v in R has N(v) intersect B={b}. Each such b is positive in M, witnessed by that removed old root: v has no neighbor in J or U. Every locally positive root in K is globally positive, since its private witness lies in U_B and avoids B and J. Each retained v in J minus R whose p_v has no neighbor in B union K is still positive. Indeed p_v is not in B (otherwise v in R), and is not in K (p_v meets J). Let ell count retained roots whose chosen representative DOES have a neighbor in B union K. Counting disjoint classes of positive roots of M and using rho(M)<=rho(I)=j gives
rho_{U_B}(K)+|L_B|<=s+ell.                                       (3)
One can minimize ell over private representative choices, or use actual row saturation rather than the representative bound. For either endpoint maximum obtained from a global critical witness, rho_{U_B}(K)>=1, so |L_B|+1<=s+ell for each endpoint. This is a necessary loss budget even when U itself is not critical.

## Expansion in a minimum counterexample

Assume a minimum-order counterexample to n<=F(a)=C a^p, p>1, and J nonempty. Every independent k-set B satisfies |N[B]|>=n-F(a-k) by considering G minus N[B]. For b in W its W-neighbor traces into J are nonempty and disjoint, so d_W(b)<=j. Consequently for independent B subset W,
|N_U(B)|>=n-F(a-k)-s-k-sum_{b in B}d_W(b)
          >=n-F(a-k)-s-k(j+1).                                    (4)
For tight B with h>=0, |U_B|<=F(z-h) by minimality (U_B proper), hence also
|N_U(B)|>=|U|-F(z-h).                                             (5)
If |U|=F(z)-Delta, then (5) gives >=C h z^{p-1}-Delta for 0<=h<=z, z>0, using (1-h/z)^p<=1-h/z. Every u in U has at most j neighbors in W by disjoint nonempty traces, so delta(G[U])>=delta(G)-j when U nonempty. Also d_U(b)>=delta(G)-j-|N(b) intersect J| for b in W. All are full-expansion inequalities, not bounded exchange tests.

## Remaining gap

A possible route is to force locally noncritical U-edges to have surplus witnesses whose matched residual roots necessarily hit enough representative rows to violate (3) together with (4)-(5), or to show that some thick subresidual is critical with small private score. The present identities do not force that contradiction. In particular all-criticality of G alone does NOT authorize treating an arbitrary residual as critical; an argument ruling out positive surplus would be needed. No exact root proof or official gate.
