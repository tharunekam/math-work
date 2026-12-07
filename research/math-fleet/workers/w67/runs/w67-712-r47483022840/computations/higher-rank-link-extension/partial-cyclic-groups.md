# Partial cyclic groups: exact multiple-repeat and singleton count

Independent continuation of cyclic-pool-groups.md. This enlarges the earlier construction without changing any of its single-repeat terms. It is a finite mathematical derivation and a lower bound, not an evaluation of the Turan density and not a kernel receipt.

Use the notation of that file: k>r>=4, a>=2, p=r-a, q=k-a-1, n-1=qH+c, 0<=c<q. Choose h>=2,L>=a with h-1<=c and (h-1)(L-1)<=q-c. Partition floor(n/h) disjoint groups of h colours. At source i in each group, every partner colour x is split into L labels and maps to type (x-i mod h,label). All ordinary outside colours have the same type map for all sources in this group: each pool type has H colours, and the nonpool types have H+1 repeated c-h+1 times and H repeated q-c-(h-1)(L-1) times. Let t be a positive multiple of L. All single-repeat counts remain the balanced E_p count P_a, by the complete-choice double count in disjoint-type-pools.md. Other multiplicity links and monochromatic internal families are as before.

## Exact count with a proper subset of the group repeated

Fix integers j>=2,u>=0,b>=0 with j+u<=h and ja+u+b=r. Choose disjoint subsets I,J of the cyclic group Z/h, |I|=j, |J|=u. Exactly the colours in I have a vertices each; J has one each. Each x in I chooses an a-subset A_x of the L labels, each x in J a singleton label subset A_x, and all unchosen group colours have A_x empty. The remaining b vertices lie in distinct ordinary outside colours.

For each nonzero offset d put U_d=union_{i in I} A_(i+d), with indices modulo h. A type (d,l) is available for the outside vertices precisely when l is not in U_d. Proof: at source i the selected other group colours use pairwise disjoint pools because the map x -> x-i is injective. Within each selected colour the labels are distinct. The outside type would collide with one of these precisely when l belongs to A_(i+d). Thus the simultaneous safe type set is the intersection of the complements of these occupied sets. The outside assignment is common, so selecting b different safe types also ensures distinct original outside colours. The count of their possible colour sets is E_b(W), where W consists of H repeated sum_{d!=0}(L-|U_d|) times, followed by the unchanged nonpool weights. In particular one must use a separate union at each offset; replacing all U_d by the same global union can strictly undercount proper subgroups.

Define S_{j,u,b} as the sum of E_b(W) over all I,J and label choices just described. Every chosen group label has t/L physical representatives; each outside colour has t. The exact count of this designated class per group is

    t^r S_{j,u,b}/L^(ja+u).

No overcount: the physical edge recovers I, J, the outside colours and all its selected labels. Since j>=2 the repeated colours uniquely recover the group among disjoint groups. Different (j,u,b) are disjoint even when j is the same (the recovered group determines which singleton colours lie inside it). These classes are disjoint from all-distinct, single-repeat, and monochromatic edges. Every repeated colour is a source with type-injective entire complement and at least two companion vertices. Hence the same full-fibre clique exclusion applies, for arbitrary k>r. It does not rely on marked-face augmentation (which permits one companion only in its different isolated-face construction) or the face-pair deficit bound.

Writing e(n,r,k) and d(k,r) as in the preceding files, sum all the specified classes:

    e(nt,r,k) >= t^r e(n,r,k)+n e(t,r,k)
       + n sum_{s=2}^{r-2} choose(t,s)t^(r-s) B_s
       + floor(n/h) t^r sum_{j>=2,u>=0,b>=0: j+u<=h,ja+u+b=r}
                          S_{j,u,b}/L^(ja+u).

Here B_a=P_a, and the other B_s are the independently chosen ordinary link counts. Taking the existing limit along multiples of L gives the corresponding numerator correction floor(n/h)*r! times the displayed sum. The old full-group construction is exactly the j=h,u=0 term. All added terms are nonnegative.

## Explicit rank-five improvement at base order nine

Take r=5,k=9,n=9,a=2,h=3,L=3. Then q=6,H=1,c=2, both pool resources are tight and there are no nonpool types. For each of the three repeated pairs, the two a-subsets have 3^2 choices. For u=0,b=1 each of the two offsets sees exactly one other repeated source; two safe outside types remain, each with one ordinary colour. Hence S_{2,0,1}=3*9*2=54. For u=1,b=0 the third group colour can have any of its three labels, giving S_{2,1,0}=3*9*3=81. The total is 54/81+81/243=1 per group, or 3t^5 over three groups. The normalized limiting numerator bonus is 360. By contrast the full-group pair construction at this same order with h=2 permits L=2,3,4,5; its respective per-pair coefficients are 5/16, 13/27, 9/16, 76/125. With four pairs the greatest numerator bonus is 4*120*76/125=7296/25 <360.

Moreover at multiplicity 3 use a separate balanced 5-type link with H'=1,c'=3, reserving two disjoint size-2 pools for the other group colours. The same single-repeat preservation argument applies. Every ordered pair in the three groups now additionally supports a (2,3) edge: the 3-fibre uses three distinct labels of the 2-link, and the 2-fibre two distinct labels of the 3-link. For t divisible by six this contributes 18 t^5/(27*4)=t^5/6, disjoint from the preceding (2,2,1) classes by support size. Its limiting numerator bonus is 20.

The balanced lower links have B_2=E_3(2,2,1,1,1,1)=44 and B_3=E_2(2,2,2,1,1)=25. Since e(9,5,9)=choose(9,5)-1=125, we obtain

    (9^5-9)d(9,5) >= 120*125 + 9*(60*44+20*25) + 380 = 43640.

This compares the same-base lower-bound constructions only; it is not claimed to beat the best known global bound, or to give equality. In particular the rank-three tetrahedron case is outside this repeated-fibre construction.

The accompanying executable replay checks the offset-specific formula against independent enumerations of all singleton colour subsets and a small physical edge model. The Lean helper is candidate source for the membership and disjoint cardinality bridge; its official compiler replay remains outstanding.
