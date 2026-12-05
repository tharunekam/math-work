# Same-ground signed sheet construction with individual lists of allowed vertices

Use the disjoint projected row groups of [ProjectedComponentCompletion.md](ProjectedComponentCompletion.md). The active old rows, chosen primitive bases and signed sheet templates are fixed before assigning their private vertices. In each group i let P_i be the number of named private vertices, disjoint across all its sheets. Supply a list L_i of actual original vertices outside its old ground and outside the chart apex, of size at least P_i. The lists may overlap arbitrarily. This criterion works directly from the actual occupied old n-rows and the protected internal tree rows of the templates. It imposes no restrictions on the number of hubs, the sizes of old intersections, or the number of groups containing a vertex.

Choose independently for each group a uniformly random injection of its P_i named slots into L_i. A row of a template on n vertices consists of S fixed old vertices and l=n−|S| named private vertices. Its random image is uniform among the binomial(|L_i|,l) physical rows S∪V for V an l-subset of L_i. This holds within a group even though its different rows are dependent.

Let R₀ be the union of all occupied nonapex n-rows of the prescribed original top columns. For each selected internal tree row in group i, introduce a unary bad event that its image lies in R₀. Its exact probability is the number of R in R₀ with S⊆R and R∖S⊆L_i, divided by binomial(|L_i|,l). These tests may omit own-group occupied rows, since every chosen tree row contains a private slot.

For distinct groups i,j, consider a selected tree row of i with fixed part S, and a nonapex n-row of any auxiliary top cell of j with fixed part T. Introduce the event that their images coincide. Its probability is zero unless |S∪T|≤n, T∖S⊆L_i and S∖T⊆L_j. Otherwise put U=(L_i∩L_j)∖(S∪T). Its exact probability is

    binomial(|U|, n−|S∪T|)
    / (binomial(|L_i|, n−|S|) binomial(|L_j|, n−|T|)).

Indeed every common outcome includes S∪T and chooses all further vertices from U. In each independent group every allowable row image has the same probability. The formula includes a row of j with no private vertices. Identical templates can be counted only once when they prescribe the same bad event. All denominators are positive.

## Three verifiable sufficient conditions

Any of the following conditions implies that the original has an acyclic same-vertex extension with full lower skeleton.

1. The sum of the listed probabilities is less than one.
2. For each group, the sum of the probabilities of the events involving that group is at most one eighth.
3. Assign each positive-probability event E a rational x_E with 0<x_E<1. Its probability is at most x_E times the product of (1−x_F) over the other events that share a group with E.

The first assertion is the union bound. The third is the asymmetric Lovász local lemma applied to independent group injections. Its variable-resampling algorithm gives actual valid injections. For the second take x_E=2 Pr(E). Each event uses at most two groups, so the sum of the neighboring x_F is at most one half. The product of (1−x_F) is therefore at least one half. [Asymmetric local lemma and variable resampling](https://courses.cs.washington.edu/courses/cse525/23sp/525-lecture-5.pdf)

When no bad event occurs, each chosen tree row only meets its own sheet. Distinct cells of the same group retain every incidence under the group injection. A sheet top cell cannot duplicate another group's old or auxiliary top cell because each of its chambers meets a selected tree ridge. After the tree eliminations each oriented sheet contributes its prescribed old vector, with cancellation on all other old coordinates. Thus the restricted determinant is a product of integral basis determinants. The remaining physical cone simplices give the complete extension, as in the cited projected-column construction.

The source replay enumerates possible row images independently of the closed count and verifies the two agree for all ordered pairs of fixed-part/list templates on grounds of size two through six, in every possible positive row size. This is a finite check of the local probability formula. The general existence statement above follows from the independent injections, the local lemma and the signed determinant construction.
