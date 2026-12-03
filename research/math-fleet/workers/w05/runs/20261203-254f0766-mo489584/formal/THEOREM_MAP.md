# MO 489584: exact Lean interfaces and remaining bottleneck

Checkpoint scope: auxiliary formalization and a read-only map of the existing
upstream reductions. This is **not a full solution or a submission candidate**.
The root worker owns the full target claim (w05 generation 14, target generation
1; root reported CONTROL revision 914 verified).

## Exact target

Upstream `OMA.S_mo_489584.main` says that a positive natural-number denomination
set S equals `{2^k | k : ℕ}` provided:

1. Each a in S has a larger b in S with b ≤ 2a.
2. For each D there is a in S with every larger c in S satisfying a + D < c.
3. Every positive integer has a unique shortest multiset representation using S.

`IsRep S n M` is `(∀ x ∈ M, x ∈ S) ∧ M.sum = n`. `UniqueSSR` supplies existence,
minimal cardinality, and equality of every representation attaining that minimum.
Multiplicity is allowed. The conclusion covers the whole infinite set, so any
finite exclusion or additional necessary condition alone does not prove it.

Sources are pinned to upstream checker commit
`2629f13fdae458a97385897aae61d550efc925f3`.

## Useful public R1 declarations

All names below have namespace `OMA.R_mo_489584_R1` and import
`OMAReductions.R_mo_489584_R1`.

| Declaration | Exact mathematical service |
| --- | --- |
| `pair_forces` | From a,b,c,d in S, a+b=c+d>0, a≠c and a≠d, infer a+b in S. |
| `no_doubled_step` | If d,2d,x are in S, d>0 and x≥2d, then x+d is forbidden under unbounded gaps. |
| `no_power_difference` | If low,2low,high,x,y are coins, 0<low<high, x≥2low and y+low=x+high, derive False. |
| `triple_obstruction` | Distinct three-coin representations x+a+b=B+p+q, with forbidden a+b,p+q and an explicit gap below x, force a coin z with x<z≤x+a+b. |
| `first_deviation_three_offsets` | For first nonbinary x above B=2^k, rules out x+3=B+2^p+2^q, and forces x+5 in S when either x+5 or x+6 equals that sum (p<q<k). |
| `no_isolated_bit_offset` | Rules out x=B+2^r+1 for 3≤r<k. |
| `no_adjacent_offset_five` | Rules out x+5=B+3·2^i for i+2≤k. |
| `no_power_offset_five` | Rules out x+5=B+2^j for 0<j<k. |
| `first_two`, `first_eight` | Force the exact binary prefix through 8. |
| `halve_uniqueSSR` | If 2 is a coin and 1 is the only odd coin, `{a | 2a ∈ S}` retains UniqueSSR. |
| `halve_admissible` | Under the same parity condition, all four root hypotheses survive halving. |
| `original_of_only_odd` | A uniform theorem that 1 is the sole odd coin implies the entire root theorem by repeated halving. |
| `odd_frontier` | For least extra odd coin 2q+1, prohibits even-coin pairs with half-sum q+1; converts even-coin triples with half-sum q+2 into pairs. |
| `least_departure` | Given any nonbinary coin z, produces first nonbinary x≤z with 2^k<x<2^(k+1), k≥3, precise binary prefix, and three-coin obstruction. |

R1 H1 and H2 remain full infinite assertions excluding a least extra odd coin.
H1 assumes it is the first nonbinary coin. H2 allows an earlier even departure.
Their extra two- and three-sum restrictions have already been proved; establishing
them again does not discharge either H1 or H2.

## What R2 already establishes

R2 has extensive **private** helpers in `OMA.CoinWindow489584`:

- Three distinct pairs `(x,x+d)`, `(y,y+d)`, `(z,z+d)` with d>0 and x<y<z
  produce an infinite progression of pairs. Unbounded gaps therefore prohibit
  three occurrences of any positive difference.
- Consequently each difference has multiplicity at most two. Every finite
  `A ⊆ S ∩ [x,x+n]` satisfies `A.card^2 - A.card ≤ 4*n`.
- Unique shortest representations and growth can be tested on finite prefixes.
  Compactness converts surviving prefixes at every cutoff into an infinite S.
- Binary Hamming-weight comparisons exclude a finite initial offset window and
  some infinite families with separated high bits. These are already included
  in the explicit `Unexcluded k r` premise of R2 H1/H2.

R2 H1/H2 ask for a finite failure certificate for **every** unexcluded first
offset r between 0 and B=2^k, split at B/2. There is no uniform bound on k, r,
or the necessary prefix length. Checking more individual offsets cannot close
the quantified theorem without an additional uniform argument.

## R3's clean quantitative bridge

`OMA.R_mo_489584_R3.correcting_coin` is public. Given first nonbinary coin
`A=B+r`, B=2^k, 0<r<B, and the exact initial binary prefix, it returns t and C
such that:

- C is a coin and A<C≤A+t;
- t≤r, 8t≤5B, and 13t≤5A;
- `popcount(A+t-C) < popcount(t)`;
- `(A+t)/B + popcount((A+t)%B) = popcount(t)+1`.

This comes from a tie between the all-binary representation and the
representation beginning with A. The global shortest representation must be
strictly shorter, and its largest coin supplies C.

R3 H1 and H2 each require the same substantial conclusion:

```lean
∃ D : ℕ, ∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ a + D
```

Their premises omit the unbounded-gap hypothesis. They split at C<2B versus
2B≤C; the second branch also records B≤2r. Thus a uniform proof that a
nonbinary correction generates three occurrences of any positive difference
would discharge this bounded-gap conclusion via the reusable helper below.

## Reusable auxiliary file

`UniqueSSR.lean` has namespace `OMA.CoinResearch489584`:

| Declaration | Service |
| --- | --- |
| `IsShortest` | Packages representation validity and the minimal-cardinality property. |
| `shorter_of_equal_length` | For n≥1, distinct valid multisets L,R with equal cardinality force an actual shortest M with M.card<L.card. |
| `eq_of_shortest` | Two shortest representations of a positive n coincide. |
| `shortest_part` | If U+V is shortest, then U is shortest for U.sum. |
| `three_equal_steps_progression` | From three pairs at difference d, returns both z+nP and z+nP+d as coins for all n, P=x+y+d. |
| `bounded_gaps_of_three_equal_steps` | Supplies the exact bounded-gap conclusion using D=z+P. |
| `no_three_equal_steps` | Contradiction with the root's unbounded-gap hypothesis. |

The first three arguments generalize proof fragments already present in R1/R3.
The repeated-difference argument is extracted, with credit, from R2. These are
interfaces for ongoing work, not a novel resolution of the mathematical gap.

## Hardest remaining statement

No existing reduction proves that an arbitrary first nonbinary coin forces
bounded gaps. The main missing bridge is from the local repairing coin C and
binary-weight improvement to a globally propagating configuration. One precise
sufficient target is to construct d>0 and x<y<z with all six elements
x,x+d,y,y+d,z,z+d in S. R2 already settles everything after that configuration.

An alternative complete route is to prove uniformly that the first extra odd
coin cannot exist. R1 then provides the parity descent. Either route must handle
arbitrarily large first deviation; finite certificate expansion alone is not
a completion claim.
