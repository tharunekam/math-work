# Frequency of below-one original counts in physical time

For an original multiset B₃ set of natural numbers A, write C(T) for the number of its elements in [1,T]. Let E consist of the positive integers T for which C(T)/T^(1/3) < 8000/8001. Finite A are included. The moving-window estimate yields

* lower natural density of E at least 37/509316701256, approximately 7.2646351·10⁻¹¹.
* lower logarithmic relative density of E in every interval [X,Y] with log(Y/X) tending to infinity at least log(7986/7985)/log(2662), approximately 0.00001587797967.

Both constants are uniform in A. The same estimates hold for the physical count of sites of A in the progression t+q, t+2q, …, t+Tq, for arbitrary t≥0 and q≥1. The integer counted as time in this last assertion is T.

## The finite input

For every integer m≥64·17769884893 the shifted finite grid supplies an integer j with m<j≤3992m such that every integer in [L,U] belongs to E, where L=(j+floor(m/2))³ and U=(j+m)³. The grid, the finite counting-function application and the strict real-ratio application are staged on the immutable source 63c7c127cb046cc46e8b18f1d07e6f1bf7dbafd1 under the names Erdos41.DisplacedPhysicalWindow.headroom and Erdos41.DisplacedPhysicalUpstream.real_window. The earlier raw grid has a pinned passing kernel receipt. The original-signature replay of these new applications is pending. The deductions below are mathematical consequences of this finite input.

## Ordinary counting

Write s=j−m. The exact polynomial identity

    8(j+m)³ − (2j+m)³ = 37m³ + 42m²s + 12ms²

and 2(j+floor(m/2))≤2j+m give 8(U−L)≥37m³. All U−L+1 integers are positive and at most (3993m)³. Consequently, for every N≥(3993m)³,

    8·#(E∩[1,N]) ≥ 37m³.

For large N choose the largest m with (3993m)³≤N. Then N<(3993(m+1))³ and m tends to infinity. Division gives a lower bound of

    37/(8·3993³) · (m/(m+1))³

for the proportion through N. Taking its lower limit gives the stated natural density.

## Moving logarithmic counting

Take m_k=2·2662^k and omit the finitely many k below the stated rank threshold. Within the physical scale band [(3m_k/2)³,(3993m_k)³] there is an interval [L_k,U_k] contained in E. These scale bands have at most one common endpoint for adjacent k, because 3·2662/2=3993. Since j_k>m_k, the actual interval begins strictly above the lower band endpoint. The intervals of counted times are therefore pairwise disjoint.

As j ranges from m_k to 3992m_k, (j+m_k)/(j+m_k/2) decreases. The elementary integral comparison for the decreasing function 1/x yields

    sum_{L_k≤T≤U_k} (1/T) ≥ log((U_k+1)/L_k)
                              ≥ 3·log(7986/7985).

The scale bands have common logarithmic length 3·log(2662). The number completely contained in [X,Y] is at least log(Y/X)/(3·log(2662)) minus a constant independent of X,Y,A. This follows by discarding the two endpoint bands and the fixed initial segment before the grid's rank threshold. Summing their disjoint contributions, then dividing by log(Y/X) and taking a lower limit as log(Y/X) tends to infinity, proves the stated uniform logarithmic density. The ordinary harmonic-weight denominator sum_{X≤T≤Y}1/T is asymptotic to log(Y/X) in this regime for X≥1.

## Progressions

The preimage of A under n↦t+qn satisfies the original multiset condition. Indeed, the transformed sum of an h-term multiset I is ht+q·sum(I), and the map on multisets is injective for q>0. The preimage's positive count through T is exactly the number of sites of A in the indicated progression. Its finite original B₃ window thus has the same constants, independent of t and q. The corresponding source is ProgressionWindowUpstream.lean at 77a976290dff387b6c7187bc08f03893769da9c5.

## Relation to the physical mean bound

The separate paper derivation in [PhysicalLogOccupationBound.md](PhysicalLogOccupationBound.md) bounds the moving logarithmic mean of the nonnegative normalized count by less than 0.86405. Markov's inequality there gives a logarithmic relative frequency of at least 1−0.86405·8001/8000, or more than 13.58%, below the threshold 8000/8001. The explicit disjoint intervals above instead use only the finite shifted grid. They also give an ordinary physical counting inequality at each finite N≥(3993m)³.

The density assertions concern the frequency of a fixed bound strictly below one. The conjectured zero lower limit remains open.
