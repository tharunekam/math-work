# Nested face residues and nine-fibre quadruple constructions (2026-12-14)

Lower strand only, root IN_PROGRESS. Use the existing omitted-set shadow integral and recursive completion, not an unrestricted Turan upper bound.

## Nested rounded residue theorem

Let q=r+t, H a family of t-sets, and d_F the number of blocks through a (t-1)-face. For each i-face A let U_A and D_A be the number of uncovered (t-1)-faces and total excess multiplicity through A. Write N_i=binom(q-i,t-1-i), s_i=t-i. As before s_i m_A=N_i-U_A+D_A. In the packing case (all d_F<=1), D_A=0, so U_A= N_i mod s_i. In the covering case (all d_F>=1), U_A=0, so D_A=-N_i mod s_i (congruences, not necessarily equality).

For sign epsilon=+1 (packing) or -1 (covering), define integers h_(t-1)=0 and, backwards for i=t-2,...,0,
  b_i=ceil((q-i) h_(i+1)/(t-1-i)),
  h_i=b_i+((epsilon*N_i-b_i) mod s_i),
where the remainder is in [0,s_i-1]. Then every i-face has U_A>=h_i in a packing or D_A>=h_i in a covering. Proof: the sum over (i+1)-faces B containing A of U_B (respectively D_B) is exactly (t-1-i)U_A (respectively D_A). There are q-i such B. Induction gives the rounded b_i bound, and the congruence gives the smallest admissible integer >=b_i. In particular, packings have m<=(N_0-h_0)/t, coverings have m>=(N_0+h_0)/t. This strengthens the independent-face residue theorem by propagating divisibility constraints through all dimensions.

For q=9,t=4 the packing sequence (h_0,h_1,h_2,h_3)=(12,4,1,0); covering sequence (16,5,1,0). Thus at most 18 marked quadruples in a packing, at least 25 in a cover. Both bounds are attained by explicit families in the replay. In particular minimum covering cardinality 25 is proved by incidence, not by MILP optimality status. The one-level bound gives only 12 for cover excess; nested rounding raises it to 16.

## Equality regime with mixed signs, q=9

At each pair A, U_A-D_A is odd, so U_A+D_A>=1. Consequently U+D>=12. If equality, every pair belongs to exactly one defect triple; that triple is either uncovered or repeated exactly once. The defect triples are STS(9). Each point has total defect degree four. By the vertex congruence 4-2D_A=1 mod 3, its repeated-triple degree D_A is zero or three. Hence the number D of repeated defect triples equals the number of points of repeated degree three. The global congruence D-U=0 mod 4 implies D even. If D>0, a point in three repeated triples has six distinct neighbors (Steiner pair uniqueness), all also repeated points, so D>=7. Since D<=9 and even, D=8. Thus equality has only (U,D)=(12,0) or (4,8); both realized by the listed witnesses. In the latter the four uncovered triples form a star of triples through the unique point of repeated degree zero. The mixed family has 22 marked blocks.

## Infinite projective packing construction

For q=3^a, a>=2, take the projective line P^1(F_q), of size q+1. Images of the four-point subline P^1(F_3) under PGL(2,q) form S(3,4,q+1). Indeed PGL acts sharply 3-transitively: a unique fractional linear map sends any ordered distinct triple to any other, by normalizing to infinity,0,1. All permutations of P^1(F_3) are realized by PGL(2,3) (sharp 3-transitivity on four points). Consequently every unordered triple belongs to exactly one image of the subline. Delete infinity and all blocks through it. The remaining marked quadruples are a packing on q labels; the uncovered triples form S(2,3,q) (unique block extending infinity and any pair). In coordinates the fourth point of a finite triple a,b,c is (c(a+b)-2ab)/(2c-a-b), with infinity if denominator zero. In characteristic three the uncovered triples are exactly those with a+b+c=0. Hence U=q(q-1)/6, D=0, and m=(binom(q,3)-U)/4. Pair parity forces U>=q(q-1)/6 for every packing at odd q, proving maximum packing cardinality for this infinite family. Every maximum packing has this same shadow histogram: n_3=U(q-3), n_4=binom(q,4)-m-n_3, b_1=m(q-4), b_0=binom(q,5)-b_1, remaining entries zero. No two uncovered triples share a pair, and no two marked quadruples share a triple. Thus all maximum packings have the same score at fixed rates (not claiming optimality among nonmaximum packings). Gives explicit rational lower constructions at ranks r=3^a-4 and the existing capacity-join extension.

## Exact q=9 lower witnesses

Local exploratory MILP found the 22-block mixed family and 25-block full cover; the independent labelled histograms and exact Fraction replay do not rely on MILP. The packing was built by F9 arithmetic. Geometric grid followed by three coordinate sweeps selected common positive rates for occupancy partitions (1^5),(2,1^3),(2,2,1),(3,1,1),(3,2) respectively 2962,60000,160000,160000,2160000; mandatory missing (4,1). Each witness had 30 coordinate trials and seven strict accepted moves. At these rates the exact rational evaluations, floored at 50 decimal digits:
- packing 18 blocks: 52508240570186983637874005541861828500038902956370 / 10^50;
- mixed 22 blocks: 53340302666909910368639624862897981774613236495770 / 10^50;
- full cover 25 blocks: 53626432902046388638819847121739170191682352953360 / 10^50.

The full cover and mixed family strictly exceed the prior restricted rank-five triple construction upper endpoint 53294911377499741397268626069534584097203325976745 / 10^50. No full-catalogue comparison or global score optimality over quadruple families/rates. Exact cardinality packing/covering and minimum mixed total defect are closed at q=9. No new kernel credit.
