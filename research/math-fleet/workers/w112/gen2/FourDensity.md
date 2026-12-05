# A four-density bound from exterior labels

Let p≥2, k=m−p≥4 and h=k−1. Suppose Y is an integral-acyclic complex containing all (p−1)-faces and M is a nonempty stopping subfamily of its missing p-faces. In ordinary mathematics,

`|M| > 4k−3.`

Consequently the registered parent admits an extension whenever its initial number of missing n-faces is at most 4(m−n)−3. For codimension at most three the already accepted canonical result has no density condition. The inclusive bound has a written derivation and awaits formal verification.

Fix a physical (p+1)-face T having odd M-incidence. Write A for its marked omission vertices, a=|A|, and W for its h exterior vertices. Stopping excludes a=1. For w∈W let E_w be the graph of omitted pairs x,y given by the selected p-face (T∖{x,y})∪{w}. Every marked vertex is covered. A trace whose omitted pair lies in A cannot occur at every w, since both inside enlargements are already marked and the resulting full star contradicts the original signed-chain filling.

For each unlike pair v,w, at least one member of M has exactly these two exterior vertices. Every omitted edge occurring in just one of E_v and E_w must lie in the inside omitted triple of one such physical face. If there is exactly one such face, *all* edges in the symmetric difference lie in its omitted triple. This is impossible when E_v and E_w are disjoint and carry at least five edges in total, as a triple contains only three pairs. These costs count actual members of M, including multiple faces over the same exterior pair where forced.

## At least five marked vertices

Every label has at least three traces. Two different labels give at least h−1 distinct unlike pairs, since the complete multipartite graph on the labels is connected. Thus |M|≥a+3h+(h−1)≥4k. When all labels are the same, a label edge cannot have two marked endpoints, by the full-star obstruction. The a marked vertices therefore require at least a traces at each w, again giving more than 4k−3.

## Three marked vertices

With one label type, a size-two label would consist of two eligible internal pairs, which cannot occur everywhere. A size-three label is excluded by the constant-case three-edge graph and the cancelling-star pairing in the [three-density equality argument](ThreeDensityEquality.md). That contradiction uses only the constant trace family and does not require the absence of additional two-exterior faces. A size of at least four costs at least 3+4h=4k−1.

If all labels have size at least three and vary, the h−1 unlike pairs give |M|≥3+3h+h−1=4k−2.

If there are exactly two types and one has size two, its two traces are internal pairs of the three marked vertices. Each must be absent from the other label or its entire ridge star is missing. Both types cannot have size two, since two two-element subsets of these three pairs necessarily intersect. The types are therefore disjoint and their total size is at least five. Each mixed exterior pair requires at least two physical faces. If u≥1 exterior vertices have the small type and v≥1 have the other, u+v=h and

`|M| ≥ 3+2u+3v+2uv ≥ 4h+2 = 4k−2.`

For the last inequality, 2u(v−1)≥v−1.

If there are at least three types, choose three exterior representatives with mutually distinct labels. Their three pairs differ. Every other vertex differs from at least two of those representatives, giving at least 3+2(h−3)=2h−3 unlike pairs. This gives |M|≥3+2h+(2h−3)=4k−4. Equality forces each label to have exactly two traces. The entire physical budget is exhausted by the marked facets, the single-exterior traces and exactly one face over each unlike pair. The all-small classification in [TraceSmall.lean](TraceSmall.lean) applies with these exact hypotheses, displaying a common (p−2)-core for M. The original-chain [graph-cut theorem](GraphCore.lean) rules that out. This excludes equality at 4k−4.

## One additional face

A stopping family has a useful stability property. If one member s omits u from a proposed common core K, then for every z outside s other than u, stopping at s∪{z} supplies a second member containing z and still omitting u. The witnesses for distinct z are distinct because each contains just one vertex outside s. Including s itself gives at least k members omitting u. Thus fewer than k exceptions to a proposed core imply no exceptions at all.

It remains to exclude 4k−3 in the case of at least three label types. First suppose every label has size two. All single-exterior and zero-exterior faces contain K=T∖A. For an unlike exterior pair with just one physical face the pair of asymmetric eligible edges forces its two-exterior face to contain K, as in the equality argument. If there are d faces in excess of the base count 3+2h+(number of unlike pairs), the number of faces omitting some element of K is at most 2d. Indeed, faces in uncounted cohorts cost one each. A multiple unlike pair containing b≥2 faces costs b−1 extra and can contribute at most b≤2(b−1) exceptions. Here d≤1, so the preceding stopping argument at any u∈K excludes every exception since k≥4. The integral graph-cut contradiction again applies. More generally, in the all-small case a nonempty stopping obstruction costs at least 4k−4+⌈k/2⌉.

Otherwise the budget allows exactly one label vertex of size three, and every unlike pair has just one physical face. Four or more label types are impossible: beginning with four representatives yields at least six differing pairs and each further vertex adds three. For h≥4 this gives 3h−6≥2h−2 unlike pairs. Together with the extra single trace the bound would already be 4k−2. Hence there are exactly three types, two distinct small types and the unique large type. Write the two small labels as {q,a} and {q,b}, where q,a,b are the three eligible omission edges. The large label omits q, as otherwise q is universal. It meets both small labels, since disjoint labels of sizes two and three require two physical faces above the mixed pair. Therefore it equals {a,b,c} for some ineligible edge c. Compare this label with {q,a}. Their symmetric difference is {q,b,c}. A single physical two-exterior face would have to omit a triple of T containing all three edges. The distinct eligible edges q,b already span exactly the three marked vertices A. No ineligible edge c is contained in A. This last contradiction proves the claimed strict bound.

For the H2 application choose a maximal extension and take its entire deficient p-layer. For the parent take p=n. When n≥3 and codimension k≥4 the established lower-skeleton condition applies because 4k−3<(k+1)². Complete that lower layer first, then use the bound just derived. Both enlargements preserve original dimension and integral acyclicity; the number of missing n-ridges can only decrease. Dimensions one and two are covered by the canonical results.

Known kernel receipts are recorded in [ThreeDensityAndGraphCores.md](ThreeDensityAndGraphCores.md). The complete symbolic parent at the smaller inclusive 3k boundary has Lean source in [ThreeDensityRoot.lean](ThreeDensityRoot.lean). At this writing its integrated verification is pending.

## Four-block lower-skeleton consequence

Put k=m−n≥3 and n≥3. If a maximal extension has an absent (n−1)-face, write q=n−1 and r=m−q=k+1. Its deficient q-layer has at least 4r−2 members. When the (q−1)-layer is complete, this is the strict stopping bound above. Otherwise q≥3, since the registered vertices are present. The [verified three-density bound](ThreeDensity.lean) at q−1 gives at least 3(r+1) missing (q−1)-faces. Their verified [one-step three-block shadow](ThreeBlockH1.lean) has at least (r+1)²+binom(r,2)>4r−2 members. Every member of this upper shadow is missing in the q-layer, by downward closure of the complex.

The first 4r−2 uniform r-sets in colex are exactly the r-subsets of an ordered (r+2)-set U omitting at least one of its four greatest vertices. This is an initial segment, since in a smaller set the highest differing element of the larger set cannot turn a missing top vertex into the presence of all four. Its size is binom(r+2,2)−binom(r−2,2)=4r−2. Its i-th shadow, for i≤r, consists of all (r−i)-subsets of U omitting at least one of the four top vertices: any such subset can be extended in U excluding its omitted vertex. Hence the sharp shadow size is binom(r+2,i+2)−binom(r−2,i+2). Apply Kruskal–Katona to the complements of the missing q-faces. The one-step and two-step upper shadows consist, respectively, of missing n-ridges and bad (n+1)-cofaces; the latter incidence implication is precisely the one proved in [ThreeBlockH1.lean](ThreeBlockH1.lean).

Consequently the registered H1 lower-skeleton extension holds whenever the initial number of missing n-ridges is less than **2k²+2**, or the number of bad cofaces is less than **binom(k+3,4)−binom(k−1,4)**. Both counts can only decrease upon extending the complex. At k=4 the thresholds are 34 and 35; at k=10 they are 202 and 589. These are consequences of the written four-density proof. The earlier three-block bounds have a pinned Lean receipt.
