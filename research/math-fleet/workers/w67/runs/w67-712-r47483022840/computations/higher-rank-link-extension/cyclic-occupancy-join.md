# Five certified cyclic occupancy templates and additive-capacity lower bounds

W67 generation 7, disjoint lower-construction strand. Mathematical finite certificates, not Lean verdicts or claims of literature priority. The cyclic orbit templates were located by integer set-cover search; exact finite enumeration below is independent of optimizer optimality.

## General lemma

Fix rank r. For q labelled fibres and a finite set M of nonnegative r-occupancies, declare precisely those r-sets missing whose occupancy belongs to M. If every nonnegative k-occupancy b of length q dominates some a in M coordinatewise, the physical hypergraph is K_k^r-free for all finite fibre sizes, including empty fibres: choose a_i vertices in each fibre. For equal sizes L, the missing count is exactly sum over a in M of product_i choose(L,a_i). Dividing by choose(qL,r) and letting L tend to infinity gives missing density C/q^r, C=sum over a in M of r!/product_i a_i!. Thus d(k,r)>=1-C/q^r. This handles repeated fibres without assuming a simple blow-up.

Here M is all distinct cyclic rotations of the listed occupancy strings. The attached replay checks every labelled k-occupancy for a coordinatewise witness; independently it sums multinomial weights and counts every ordered word of length r on q letters. Both counts equal C.

| k | r | q | C | d lower |
|---|---|---|---|---|
| 5 | 4 | 4 | 96 | 160/256 |
| 7 | 4 | 6 | 138 | 1158/1296 |
| 6 | 5 | 5 | 1030 | 2095/3125 |
| 7 | 5 | 6 | 1146 | 6630/7776 |
| 7 | 6 | 6 | 13224 | 33432/46656 |

Exact orbit representatives:
- (k,r,q)=(5,4,4): `0004 0022 0031 0103 0202 1111`
- (k,r,q)=(7,4,6): `000004 000013 000202 002101`
- (k,r,q)=(6,5,5): `00005 00014 00023 00032 00041 00203 00221 00311 00401 01103 01121 01202`
- (k,r,q)=(7,5,6): `000005 000014 000023 000032 000041 000212 000302 001202 002003 010103 010121`
- (k,r,q)=(7,6,6): `000006 000015 000024 000033 000042 000051 000204 000222 000303 000402 001005 001014 001023 001131 001203 001302 001311 002004 002013 002031 002103 002112 003021 003201 004101 010104 010122 010212 010221 011103 012021 020202 111111`

In particular the rank-four simplex certificate gives d(5,4)>=5/8, strictly larger than the prior 19/32. Its elementary proof: missing patterns are monochromatic, any two pairs, 3+1 at two of the three possible relative offsets, and a transversal. A 5-set with a multiplicity >=4 contains a monochromatic edge; with two multiplicities >=2 it contains two pairs; with a triple and two distinct singles it contains a 3+1 of an allowed offset; otherwise it has four occupied colours and contains a transversal. These cases exhaust all occupancies. The rank-five simplex bound is 419/625, larger than 374/625.

## Additive capacity and optimal allocation within joined blocks (all ranks)

If block i is K_(c_i+1)^r-free with missing limiting density p_i>0, put complete cross-block r-edges between blocks, retaining internal graphs. A clique has at most c_i vertices in block i, so the joined graph is K_(1+sum c_i)^r-free. With limiting block masses w_i, sum w_i=1, the missing density is sum p_i w_i^r. By Holder,
  1 <= (sum p_i w_i^r)^(1/r) (sum p_i^(-1/(r-1)))^((r-1)/r).
Equality is attained by w_i proportional to p_i^(-1/(r-1)). Thus
  d(1+sum c_i,r)>=1-(sum p_i^(-1/(r-1)))^(-(r-1)).
This general principle is elementary; the new concrete coefficients are the certificate inputs, not a claim that the principle is novel. Rational approximations suffice. The empty r-graph supplies c=r-1,p=1, and the old cyclic construction supplies c>=r. If one block has p_i<((r-1)/c_i)^(r-1), and all others satisfy the non-strict bound, the reciprocal sum is strictly larger than sum c_i/(r-1), yielding a strict improvement over the classical cyclic coefficient at combined capacity.

For rank four use c=4 with coefficient p c^3=24, and c=6 with coefficient 23. Every even q=k-1>=4 is 4a+6b for nonnegative integers a,b. With mass proportional to capacity,
  d(k,4)>=1-(96a+138b)/q^4>=1-24/q^3.
Every odd q>=7 is 3+4a+6b; include an empty block of capacity 3. This gives
  d(k,4)>=1-(81+96a+138b)/q^4>=1-(24+9/q)/q^3.
These cover q>=4 except q=5, for which the earlier selective star bound remains. At multiples of six, d(k,4)>=1-23/q^3. At multiples of five or six in rank five, new coefficients are 206 and 191, respectively (instead of 256). At multiples of six in rank six, the coefficient is 2204 (instead of 3125). The joining lemma also permits mixed capacities and optimal unequal block masses.

No general upper bound, exact limiting value, or literature-best assertion follows. A separate tentative rank-six seven-fibre search candidate did not pass independent transcription replay and is excluded.
