# A minimal forbidden nine-product pattern in the full B₃ gap set

For an ordinary B₃ set B⊂ℝ write D for its full set of positive gaps. For fixed α,β>0 the set H={d>0: αd,βd,(α+β)d∈D} is sum-free. In particular D contains no multiplicative product P·Q of two positive Schur triples P={a,b,a+b}, Q={c,d,c+d}, even when both triples consist of rationals or integers. This is a pointwise restriction with no frequency exceptions or size cutoff. Applying it to a rescaling of D gives the identical restriction on every multiplicative environment rooted at an individual gap.

Indeed, if d₁,d₂,d₁+d₂∈H, put X={0,d₁,d₁+d₂}. All three gaps of X pass the test in *SchurGapMantel.md*, in contradiction to its triangle-free conclusion. This yields the product formulation on taking P={α,β,α+β}.

## All nine entries can be individually necessary

Take the one fixed product {1,100,101}·{1,10,11}. Its nine entries are distinct. Removing any one leaves eight gaps simultaneously realized in a five-site ordinary B₃ row of positive integers. The following rows have precisely the indicated missing entry among the nine.

| Missing | Row |
|---:|---|
| 1 | 1, 12, 102, 112, 1112 |
| 10 | 1, 12, 1011, 1012, 1112 |
| 11 | 1, 11, 1011, 1111, 1112 |
| 100 | 1, 102, 1101, 1102, 1112 |
| 1000 | 1, 1011, 1101, 1111, 1112 |
| 1100 | 1, 1001, 1011, 1012, 1112 |
| 101 | 1, 101, 1101, 1111, 1112 |
| 1010 | 1, 1001, 1101, 1102, 1112 |
| 1111 | 1, 1000, 1001, 1011, 1101 |

For a conceptual construction suppose the missing row and column labels are p and q. Sign the other two labels of each triple so that s₁+s₂=p and t₁+t₂=q. Use the five sites 0, −s₁t₁, −s₂t₂, s₁t₂, s₂t₁ and translate them into the positive integers. Differences from zero supply |s_i t_j|. The four cross differences supply |p t_j| and |s_i q|.

To check ordinary B₃ before specializing, replace 100 and 10 by independent formal variables U,V. The two choices (s₁,s₂) are an invertible integer basis of the two formal coordinates 1,U, and likewise (t₁,t₂) for 1,V. Thus the four products are independent in the group on the four symbols 1,V,U,UV; changing signs on two preserves independence. They and zero form a B₃ set. In the specialization (U,V)=(100,10), four signed coefficients in a difference of two triple sums have absolute value at most 6, since each site has coefficients in {−1,0,1}. Reduction successively modulo 10 shows that no new zero can appear. The exact replay enumerates all 35 unordered triples per row and tests all nine products as positive differences. [nine-schur-gaps.js](nine-schur-gaps.js)

## Which finite numerical sets can occur as the entire H?

Allowing α,β to vary, the nonempty finite H arising from integer B₃ rows are precisely the nonempty finite sum-free sets of positive rationals up to a common real scaling (and precisely all such rational sets if α,β are restricted to positive rationals). Necessity of sum-freeness is above. If H≠∅ and B consists of integers, αH⊂ℕ, so H has rational ratios. The empty set is realized by a one-site row.

For sufficiency first clear denominators to prescribe a finite sum-free set S of positive integers. Choose integer T>3 max S, with T≥3, and set α=T, β=1. Build one independent tag f_s for each s∈S, with three sites f_s, f_s+s, f_s+(T+1)s. The allowed internal gap weights are w∈S ∪ TS ∪ (T+1)S. Their equality and addition relations have exactly the following forms:

* two equal positive weights belong to the same scale and the same s;
* a Schur relation w+w'=w'' is the single-tag s+Ts=(T+1)s.

Indeed write the weights in coordinates (coefficient of T, constant) as (0,s),(s,0),(s,s). Equality of up to three signed weights forces both coordinate equalities by T>3 max S. Within any one direction the sum-free condition on S excludes a Schur relation. To reach a diagonal by adding one horizontal and one vertical coordinate, all three entries must use the same s. Adding a nonzero axis coordinate to a diagonal cannot produce another diagonal, and adding two different axis directions cannot produce an axis.

Take f_s=M Q^(index(s)) where Q>2(T+1)+6 and M>10(T+1)^2 max S. Residues modulo M force internal parts to balance separately in an ordinary triple comparison. The independent tag counts then agree by reduction in radix Q. Pair the opposite groups tag by tag. The resulting ≤3 internally signed weights give either opposite equal steps in one tag or the single-tag concatenation just classified, so the triple multisets agree. This proves B₃.

Any d∈H must yield an actual subdivided triangle in the row, by the B₃ Schur-edge lemma. Its middle y satisfies (T+1)y=Tx+z or (T+1)y=x+Tz. Reduction modulo M and then in radix Q shows the three tags must all coincide: in the formal comparison the positive coefficients on two endpoints can represent (T+1) on one tag only when both share it. The actual triangle in that tag uses all three sites, so its longest gap is (T+1)s and d=s. Conversely every s∈S gives its required three gaps, so H=S exactly. Replace α and β by a common multiple to undo the original clearing of denominators, or by an arbitrary positive common factor to realize any prescribed real dilation. [SchurGapMantel.md](SchurGapMantel.md)

The exact full-target obstruction and this realization theorem leave the unrestricted Erdős 41 cardinality claim open.
