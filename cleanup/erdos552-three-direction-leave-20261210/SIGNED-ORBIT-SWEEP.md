# Exact signed-orbit sweep and inverse rigidity

Generation 36, existing W9061569/W103 forbidden-order support. Preserve classical affine polarity and the matching repairs from ODD-FIELD-POLARITY-SURGERY.md, PARTIAL-DEGREE-SURGERY.md and SHORT-PROGRESSION-ORBITS.md. The following results concern this repair model, not arbitrary regular graphs.

## All progression lengths over prime fields

Let p = 1 mod 6 be prime, h=(p-1)/2, and z be a nontrivial cube root of unity in F_p. Represent F_p*/{±1} by 1,...,h using the least absolute residue. Multiplication by z partitions it into h/3 triples. For each triple write its sorted representatives a<b<c. For an integer 0<=L<=h define
    E(L) = number of triples with b<=L<c.
Then for every even k>=2 with k<=p-1-2L-2E(L), the existing surgery realizes order (k+1)p-(L+1). For p=7 mod 12 the bound is the exact matching capacity for *every* nonzero scalar multiple of the symmetric progression D={i-L/2:0<=i<=L}.

Proof. A triple with t representatives <=L has t occupied signed difference classes, where S=D-D minus zero is {±1,...,±L}. Its matching loss, relative to six usable labels, is f(t)=0,2,6,6 for t=0,1,2,3: the six-cycle loses an antipodal pair for each occupied bad difference class, and two remaining antipodal labels cannot be matched. Equivalently f(t)=2t+2*1_{t=2}. Each occupied class belongs to just one triple and there are L occupied classes in total.

If p=7 mod 12, -1 is nonsquare and each signed class has exactly one value in -F_p*². The map from antipodal label pairs to those values, [x] -> -x², is a bijection, equivariant for multiplication by w on labels and z=w² on values (choose either cube root; the orbit partition is unchanged). Scaling S permutes the signed triples and their occupancies. The matching loss is exactly sum f(t)=2L+2E(L).

If p=1 mod 12, -1 is square; each signed triple consists entirely of square or entirely of nonsquare classes, since z is square. Each triple of square classes lifts to two distinct three-cycles of actual values in -F_p*², hence to two six-cycles of labels. Each nonsquare triple lifts to none. Nonsquare scaling exchanges these types. The *sum* of the losses for D and its nonsquare multiple is twice sum f(t), so one has loss at most 2L+2E(L). The capacity is an even integer, and any even k not exceeding it can be selected by taking k/2 disjoint matched pairs. Invoke the previous graph surgery. L=0 removes one vertex; deleting none gives the unmodified full-fiber endpoint.

For p=7 mod 12 this also gives an exact O(p) arithmetic sweep of all progression capacities: increment a difference array at each b, decrement at each c, and prefix sum to get E. All triples can be generated in O(p) field operations given z. For either congruence class the guaranteed capacity is monotone: each triple contributes 6,4,0,0 in order of increasing t. Thus the largest feasible L gives a contiguous attainable interval down from (k+1)p. This removes the earlier coarse sufficient bound 3L²<p, not a general graph-theoretic upper bound.

## Exact equality criterion for arbitrary symmetric deletion sets in the surgery

Suppose p=7 mod 12, k is even, 2<=k<=p-1, and put L=(p-1-k)/2. The maximal possible deletion size in this repair model is at most L+1, and equality is attained **if and only if E(L)=0**.

For any symmetric deletion set D of size r, the symmetric nonzero difference set S has |S|/2 bad values (because -1 is nonsquare), and all |S| associated bad labels must be omitted. Thus |S|<=p-1-k. Cauchy-Davenport yields |D-D|>=min(p,2r-1); the upper bound |D-D|<=p-k<p forces r<=L+1. If r=L+1, then |D-D|=2r-1<=p-2. For r>=2, Vosper's inverse theorem applied to D and -D implies D is an arithmetic progression with nonzero step. See Hamidoune and Rødseth, An inverse theorem mod p, Acta Arithmetica 92 (2000), Theorem 2, https://matwbn.icm.edu.pl/ksiazki/aa/aa92/aa9235.pdf. For r=1, E(0)=0 and equality is immediate. Every progression of size L+1 has the same capacity p-1-2L-2E(L) by the previous argument (translations do not change differences; a symmetric representative exists). Therefore equality requires E(L)=0, which is sufficient by the construction. If E(L)>0, every allowed deletion set has size <=L, but this does NOT prohibit an arbitrary C4-free regular graph of the corresponding order.

## Regression

The exact archived JS sweep was executed in the connector's JS runtime from the same function body, then the function source and JSON result were committed. It covers 207 prime fields through 3000, 47,282 triples, 142,053 lengths, 1,035 direct two-scale label-cycle comparisons and all 66,573 nonempty symmetric sets over p=7,19,31, checking the equality criterion at all 27 positive even degrees there. The new sufficient progression length is strictly larger than the previous factor-three/short-progression guarantees in 137,597 (p,k) cases, including 6,005 with p-1-k<=100. Example p=2971, k=4: L=1457 instead of 988 (not claimed globally optimal). For p=7 mod 12 there are 3,687 equality cases and 69,585 strict cases in the sweep. These are arithmetic checks, not full graph construction tests or independent proof review. Full graph-level Lean assembly remains outstanding; no upstream filing.
