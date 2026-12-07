# Clique extensions with exact variance and obstruction losses

Let F be an r-uniform family on n vertices. Write N_i for the number of i-cliques (every set of fewer than r vertices is a clique). For each (k−1)-clique A, let a_A count the vertices extending A to a k-clique. Use μ_k=kN_k/N_{k−1} and D_k=n−k+1−μ_k whenever N_{k−1}>0. All formulas below use r≤k<n and N_k>0.

If a k-clique B and an outsider x fail to give a (k+1)-clique, collect the (r−1)-sets e minus x from all missing r-faces e in B plus x. Call their intersection J(B,x). Deleting y from B and inserting x gives a clique exactly when y belongs to J(B,x). In particular the nonnegative loss r−1−|J(B,x)| vanishes exactly when there is just one missing r-face. Define S_k as the sum of these losses over B,x and V_k as the variance of a_A under the uniform distribution on the (k−1)-cliques.

Count flagged pairs of k-sets that differ in one vertex, the first a clique and the second defective. A common (k−1)-face A contributes a_A(n−k+1−a_A). A failed extension B,x contributes k−|J(B,x)|. The ordinary extension count gives Σ_A a_A=kN_k and each (k+1)-clique contributes k+1 successful flags. The two flag counts therefore give the identity

    (k−r+1) D_{k+1} = k D_k − k V_k/μ_k − S_k/N_k.

If Q is a defective (k+1)-set and b_Q of its k-faces are cliques, then b_Q≤r: the deleted point must belong to every missing r-face. For B=Q minus x (a clique) we have |J(B,x)|=b_Q−1. Consequently S_k=Σ_Q b_Q(r−b_Q), the sum being over defective Q. Put Y=(n−k)N_k−(k+1)N_{k+1}. Since Σ_Q b_Q=Y, concavity on the integers gives S_k≥t(r−t) for t=Y mod r. This follows by combining pairs of residues; the decrease in cost is 2ab before crossing r and 2(r−a)(r−b) after crossing it. This second correction holds for all clique levels k.

The unrefined inequality is the classical hypergraph Moon–Moser inequality of de Caen. Both loss terms above are exact at the level of each actual family. Dividing by k times C(k−1,r−1) gives a telescoping formula. If N_t=0, N_{t−1}>0 and r<t≤n, then

    (n−r+1)(1−N_r/C(n,r)) =
      (n−t+1)/C(t−1,r−1)
      + Σ_{k=r}^{t−1} [ k V_k/μ_k + S_k/N_k ]/[ k C(k−1,r−1) ].

The sum is empty when t=r, where the same endpoint is immediate. Equality in the usual finite upper bound requires constant a_A and a unique missing face in every failed extension, at each level in the sum. At nonintegral μ_k, V_k is at least its fractional part times one minus its fractional part. Equality in that variance bound requires all extension degrees to be one of the two nearest integers.

For a family without an (r+1)-clique put L=C(n,r−1), E=N_r, Z=rE mod L. The simplex specialization after clearing denominators is

    r²E² + Z(L−Z) + L S_r ≤ [ (r−1)(n−r)+r ] L E.

First drop the nonnegative L S_r for a degree-only integer cap. A stronger bound retains L·t(r−t), where t=(n−r)E mod r in this simplex case. The second residue sharpens the degree-only cap in 24 more comparisons over the same parameter grid; at (n,r)=(8,3) the caps are respectively 40 and 39. For n≤40 and 3≤r≤10 the residue improves the floor of the uncorrected rational upper bound in 205 of the tested pairs. For example at n=10,r=3 it improves 85 to 84; sharper independent bounds are known. The replay computes every residue directly.

The independent finite diagnostic enumerates all families of every rank 2 through n−1 on n=5 and 6, checks every individual replacement against the intersection of the actual missing faces, counts both sides of the unnormalised boundary identity, and checks the integral variance loss. Run node verify.cjs. All 1,048,576 labelled triple systems on six vertices are included. The existing CliqueSwaps, CliqueDegrees, CliqueFaces, CliqueRecursion and DeCaenBound modules establish the uncorrected bound. The new code uses their Full predicate and degree and clique collections. The accompanying Lean sources cover local replacements, the physical flag bijection and the moment calculation. Native compilation is tracked separately.

Reference: D. de Caen, “Extension of a theorem of Moon and Moser on complete subgraphs”, Ars Combinatoria 16 (1983), 5–10. The finite density inequality and boundary counting argument are also described in Peter Keevash, Hypergraph Turán Problems, §9, <https://people.maths.ox.ac.uk/keevash/papers/turan-survey.pdf>. No closed form for the general Turán density follows from the calculation.

To compute a bound when (r+2)-cliques are forbidden, test the integers N_r and N_{r+1} in the two consecutive inequalities, with N_{r−1}=C(n,r−1) and N_{r+2}=0. The stored 21 examples compare the uncorrected, degree-residue and two-residue tests. For example, the uncorrected integer recurrence at n=10,r=4 admits 195 edges and the degree residue lowers the ceiling to 193. The intermediate counts listed are feasible for the inequalities. Existence of a hypergraph attaining the listed cap requires a separate construction.
