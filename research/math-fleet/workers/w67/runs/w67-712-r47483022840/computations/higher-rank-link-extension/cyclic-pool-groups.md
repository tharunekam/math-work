# Cyclic pools for several repeated fibres and singleton companions

Independent continuation of disjoint-type-pools.md. This is an exact finite construction and a limiting lower-bound inequality, not an evaluation of the limiting density or a Lean receipt. It covers patterns with at least three repeated fibres and, importantly, two repeated fibres plus singleton colours, which are absent from the previous pure two-fibre count.

Write e(n,r,k) for the registered clique extremal number and d(k,r) for its preexisting limit. Fix k>r>=4, n>=r, h>=2, a>=2, b>=0, r=ha+b. Put p=r-a, q=k-a-1, m=n-1=qH+c, 0<=c<q. Choose L>=a satisfying

    h-1 <= c,     (h-1)(L-1) <= q-c.

These are sufficient resource conditions for the construction, not universal necessity. In contrast to the pure two-fibre case, L need not be at least p: we only need a clones from each partner, not p clones from one partner. Assume t is a positive multiple of L.

## Common outside assignment and cyclic pool permutations

Take floor(n/h) disjoint groups C of h base colours. For the physical a-link at each source i in C reserve h-1 disjoint pools of L types each, each drawn from one large and L-1 small types in a balanced q-type vector for m colours. Remove the h-1 distinguished partner colours, one from each originally large type. The remaining n-h ordinary outside colours are assigned identically for all sources in C: each pool type has H ordinary colours and the types outside the pools have weights

    H+1 repeated c-h+1 times;
    H   repeated q-c-(h-1)(L-1) times.

The total is qH+c-(h-1)=n-h. Number group colours modulo h. At source i, partner j!=i occupies pool j-i mod h (nonzero); split the t clones of each group colour j into the same L equal label classes for every link that uses j. Map a clone with label l to type (j-i,l). The source's own clones may be mapped arbitrarily since they never occur in its companion set. Any leftover ungrouped source uses an unsplit balanced type link. At multiplicity a use the full p-uniform physical link defined by type-injectivity into q types. At other multiplicities choose an independently optimal ordinary link (or another designated physical link). At each source the single-repeat contribution remains exactly choose(t,a)*t^p*P_a, where P_a is E_p of the balanced q-vector on m colours: each complete choice of one clone per other base colour yields the same type-size multiset, by the disjoint-pool double count. This holds even though the pool permutations differ among sources. Set B_a=P_a and B_s=e(n-1,r-s,k-s) for the other ordinary single-repeat multiplicities.

## Exact extra contribution, with singleton colours

For each group C add edges containing exactly a clones from every group colour, and b vertices of distinct outside colours. For group colour j choose an a-subset A_j of [L] and one physical clone from each chosen label. The other repeated fibres in any source's companion set then have distinct types (different pools, and distinct labels within each pool). A singleton from an ordinary pool type (d,l) is compatible with every repeated source iff l is outside U=union_j A_j: as i runs over the h sources, its partner j=i+d runs over all h group colours. A singleton from a nonpool type is always compatible. Two singleton vertices must have distinct types, and their common outside assignment then ensures distinct colours. Thus the exact number of choices of b singleton colours is E_b(W_U), where W_U is the vector

    H repeated (h-1)(L-|U|) times;
    H+1 repeated c-h+1 times;
    H repeated q-c-(h-1)(L-1) times.

Here E_0=1, and E_b=0 when b exceeds the vector length. The omitted pool types cannot be used. Each such choice has t^b physical singleton choices. Counting clone choices for the repeated colours gives exactly

    group_bonus(t) = t^r/L^(ha) * S,
    S = sum_{A_1,...,A_h in choose([L],a)} E_b(W_union A_j).

There is no overcount: the repeated colour set recovers the unique group, and each physical edge recovers the chosen label subsets and singleton colours. This is disjoint from every all-distinct, single-repeat and monochromatic family. Except in the previously covered h=2,b=0 case, it is also disjoint from pure two-repeat edges. One may count any other compatible edge classes separately, without asserting their maximality.

For b=0, S=choose(L,a)^h. For b=1, linearity of expectation yields

    S = choose(L,a)^h *
      [n-h-(h-1)LH + (h-1)LH*(1-a/L)^h].

Indeed each label is absent from the union with probability (1-a/L)^h. More generally the number of ordered label tuples with u unused labels is

    N_u = choose(L,u) * sum_{v=0}^{L-u} (-1)^v
                             choose(L-u,v) * choose(L-u-v,a)^h.

This is inclusion-exclusion on labels required to be covered, and S=sum_u N_u E_b(W_u), a finite explicit integer independent of t or any extremal oracle.

## Clique exclusion and limit

Use the physical family from PhysicalMultiplicityLink: a mixed edge with repeated colour i of full multiplicity s must have its entire complement in the physical (r-s)-link at i, with at least two companion vertices. The extra edges satisfy these requirements exactly by the preceding type check, since their only repeated colours are the group colours. Type-injective physical p-links have no (k-a)-clique because p>=2 and only q=k-a-1 types are available. The ordinary links, base family and internal families are independently clique-free. For any hypothetical k-clique, a full repeated colour fibre of size at least r-1 forces a prohibited mixed edge with one companion (unless monochromatic). Otherwise fixing the whole repeated fibre forces a lower-rank clique in its physical link; all-distinct and monochromatic cases reduce to base and internal families. This is independent of the number of repeated fibres.

Consequently the precise finite lower bound is

    e(nt,r,k) >= t^r e(n,r,k) + n e(t,r,k)
      + n sum_{s=2}^{r-2} choose(t,s)*t^(r-s)*B_s
      + floor(n/h)*t^r/L^(ha)*S.

Taking t to infinity along multiples of L and using the known existence of the limiting density gives

    (n^r-n)d(k,r) >= r! e(n,r,k)
      + n sum_{s=2}^{r-2} (r!/s!) B_s
      + floor(n/h)*r!*S/L^(ha).

No exact limiting value is asserted. The group bonus is positive whenever S>0. For example r=6,k=8,n=9,h=3,a=2,b=0 gives q=5,H=1,c=3,L=2; the resource inequalities are both met and the three-group extra term in the limiting numerator is 3*720/64=135/4.

## Rank-five simultaneous (2,2,1) and (2,3) contributions

Take r=5,k=6,n=8 and four matched groups of two. For s=2, q=3,H=2,c=1,L=3, the ordinary E_3(3,2,2)=12. For s=3 choose at each source the same matched partner, split into L'=2 types with H'=3,c'=1; ordinary E_2(4,3)=12. Use t a multiple of six. The physical links at the different multiplicities are independent. For pattern (2,2,1), each group has S=6: the two a-subsets must omit the same label, with three choices of omitted label and two outside colours of that type. Its total limiting numerator bonus is 4*120*6/81=320/9.

Both orientations of the (2,3) pattern on each matched pair are also legal: two clones use the two distinct types in the partner's 3-link, three clones use all three types in its 2-link. Both orientations have disjoint edge sets because the source of the 2-fibre is recovered from the multiplicities. The count is eight arcs, giving 8*120/(2^2*3^3)=80/9. These edges are disjoint from (2,2,1) by their support sizes. Thus

    (8^5-8)d(6,5) >= 120 e(8,5,6) + 8*(60*12+20*12) + 400/9.

The previous directed-cycle correction at this same base order and single-repeat counts was 80/9. The extra 320/9 is exact, without improving or assuming a value of e(8,5,6). This does not claim a best known global lower bound.

## Formalization boundary

The existing physical family already supplies the clique exclusion interface. A general membership lemma using the canonical filter for the full repeated fibre removes the need for a separate proof of membership for each partition pattern. The next counting task is a dependent code over the repeated-colour group and its clone labels, plus a common safe-type transversal outside the group. The exact formula above is separate from the root (including the unsolved rank-three tetrahedron case). No official compiler or axiom claim is made here. Foreground signed spectra and row moments are untouched.
