# Capacity-eight cyclic occupancy certificates, ranks five through seven

Independent W67 lower strand, generation seven. The literal cyclic pattern lists and executed exhaustive replay are in occupancy-capacity-eight.py and occupancy-capacity-eight-receipt.json. Search used time-limited integer covering; neither optimum nor literature priority is claimed.

For each rank r=5,6,7, let M consist of all distinct rotations of the listed eight-coordinate patterns. Each has total r. The replay enumerates every labelled 9-occupancy b (11440 cases per rank) and verifies that some a in M satisfies a_i <= b_i for every i. Partition a finite vertex set into eight equal fibres and omit precisely the r-sets whose occupancy is in M. Any 9-set dominates a missing pattern and contains a missing r-subset. Thus the constructed graph is K_9^r-free, including on arbitrary unequal or empty fibres. With eight equal fibres of size L, the omitted-edge count is sum_{a in M} product_i binom(L,a_i). Dividing by binom(8L,r) and taking L to infinity yields missing density P/8^r, with P=sum_{a in M} r!/product_i a_i!. The independent replay also counts all 8^r ordered words and checks this identity exactly.

| rank | P | missing coefficient P/8 | lower density d(9,r) |
|---|---:|---:|---:|
| 5 | 1528 | 191 | 3905/4096 |
| 6 | 16864 | 2108 | 7665/8192 |
| 7 | 265784 | 33223 | 228921/262144 |

## Additive-capacity consequences

Use the preceding all-rank joining lemma (cyclic-occupancy-join.md): for a partition of q=k-1 into block capacities c_i with missing-density bound A_i/c_i^(r-1), choosing masses c_i/q gives total missing density at most sum c_i A_i/q^r. All crossing edges are present, and a clique must meet some block in more than its capacity if its size exceeds q.

At rank five capacities 6,7,8 have A<=191 by the previous certificates and this one. The capacities represent 12 through 16 via 6+6,6+7,6+8,7+8,8+8, but not 17. The interval 18 through 23 is represented by 6+6+6,6+6+7,6+6+8,6+7+8,6+8+8,7+8+8. Induction by adding 6 covers every q>=18. Thus A<=191 for q in {6,7,8,12,13,14,15,16} or q>=18. In particular d(k,5)>=1-191/q^4 for all k>=19. This reduces the cofinite threshold from q>=30 for capacities 6,7 alone.

At rank six capacities 7,8 have A=2029,2108 respectively, hence A<=2108 for every nonzero sum of 7 and 8; all q>=42 are covered (check 42 through 48 and add 7). With capacity 6 (A=2204) also available, A<=2204 for every q>=18: 18 through 23 have representations 6+6+6,6+6+7,6+6+8,6+7+8,6+8+8,7+8+8, and induction adds 6. In particular d(k,6)>=1-2108/q^5 for q>=42 and >=1-2204/q^5 for q>=18.

At rank seven, copies of the capacity-eight block give d(k,7)>=1-33223/q^6 whenever 8 divides q. This is stronger than the balanced classical cyclic coefficient 6^6=46656 in those cases. These are mathematical lower constructions, not exact limiting values, and not Lean verified or claimed literature-best.
