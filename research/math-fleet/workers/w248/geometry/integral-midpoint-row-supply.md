# More than n distinct integral midpoint rows of norm greater than n at 3.4096 log n

For every sufficiently large integer n, there are at least n^1.00005 different primitive integral rows of Euclidean norm at least n^1.000015 which occur as the bottom row of a signed integral modular word of length at most floor(3.4096 log n). The generator convention is the original four marks S,S⁻¹,T,T⁻¹. The group in this counting statement is SL₂(ℤ). Reduction modulo n can identify rows.

The result bounds the reach of one particular argument for word length along a modular translation circle. Counting *all* large primitive midpoint rows without checking whether each row has an actual congruent short partner cannot by itself give an o(n) upper bound at the full cutoff 6.8192 log n. The actual paired-row theorem in average-rational-line-midpoint-cusps.md goes further on a density-one set of moduli.

## A finite digit distribution

Let C_k=[[k,1],[1,0]] for 1≤k≤6. Independently sample digits with probabilities (1510,38954,46690,11668,1122,56)/100000. Denote the mean marked cost E(k+1) by D=3.72106, and let H be the Shannon entropy in natural units. For an even number t of digits, the product A_t=C_{k_t}⋯C_{k_1} lies in SL₂(ℤ). Writing R=[[1,1],[0,1]] and L=[[1,0],[1,1]], the product is R^{k_t}L^{k_{t−1}}⋯R^{k_2}L^{k_1}; L=S T⁻¹ S⁻¹. Its marked length is at most ∑(k_i+1), using two rotations per L-run. Different ordered digit strings give different matrices by uniqueness in the positive R,L monoid. Equivalently one recovers the runs by positive subtractive Euclidean division on the columns.

Write A_i(1,0)ᵀ=(a_i,b_i)ᵀ, x_i=b_i/a_i. Starting from x_0=0, one has x_i=1/(k_i+x_{i−1}) and log(a_i/a_{i−1})=log(k_i+x_{i−1}). The interval [0,1] is invariant, and each map f_k(x)=1/(k+x) is decreasing. For i≥5 the composition of the previous FOUR f-maps is increasing, so substituting zero for x_{i−5} gives a lower bound on x_{i−1}. Thus, up to four endpoint terms, log a_t dominates a sum of a bounded function of five consecutive digits. Its mean per digit is

G = E log(K₅ + f_{K₄}∘f_{K₃}∘f_{K₂}∘f_{K₁}(0)).

By the law of large numbers for digits, the average marked cost and negative log-probability converge to D and H. Splitting the five-digit windows into residue classes modulo five gives the law of large numbers for the lower bound on log a_t as well. In particular for every fixed ε>0 and all sufficiently large even t a set of total probability at least one half has marked cost ≤t(D+ε), −log word probability ≥t(H−ε), and log a_t ≥t(G−ε). Its cardinality is at least exp(t(H−ε))/2. Also b_t=a_{t−1}≥a_t/7, since every digit is ≤6 and x_{t−1}≤1. Thus the Euclidean norm of its primitive bottom row is ≥a_t/7.

For a fixed bottom row, two determinant-one completions differ by left translation T^k. For completions of marked length at most m this implies |k|≤2m, because the integral signed translation T^k has marked length |k| (the projective positive free-product normal form, or the marked integral row formula). At most 4m+1 completions contribute. Dividing by this polynomial factor preserves the asserted exponential rates.

## Exact exponents

The accompanying integer script sums the 6^5 positive rational terms. To lower-bound each logarithm it removes powers of two, then uses the first seventeen positive terms of 2 atanh((z−1)/(z+1)) for z∈[1,2]. Each summand is individually truncated downward to a multiple of 10^−15. This gives H/D≥0.293307931151375 and G/D≥0.293296508657231. Their products with 3.4096 are ≥1.000062722053728 and ≥1.000023775917694 respectively.

Take t to be the largest even integer with t(D+ε)≤floor(3.4096 log n). Choosing ε sufficiently small leaves the claimed exponents 1.00005 and 1.000015 after counting completions and converting the top coordinate to the bottom-row norm. This supplies an explicit lower bound on competing integral midpoint rows, irrespective of their reductions.
