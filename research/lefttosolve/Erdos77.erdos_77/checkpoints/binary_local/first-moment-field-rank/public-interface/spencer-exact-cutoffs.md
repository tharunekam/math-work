# Exact dyadic cutoffs for Spencer’s local-lemma certificate

Set E = choose(k,2), n = k·2^t and L = 2(E·choose(n,k−2)+1). For each k ≥ 2, the inequality exp(1)·L ≤ 2^E holds exactly when t < floor(k/2) − δ(k), with subtraction truncated at zero. Here δ is 2 for k=4 or k=6. Among all other k, δ is 1 for even k≤244 or odd k≤15, and 0 otherwise.

For k≥248 and 2t+2≤k, the squared factorial bound 144·k⁴·(k^k)² ≤ 8^k·(k!)² implies 3L≤2^E. The exponent comparison after clearing (k−2)! is 3k−4+2t(k−2)≤k(k−1), equivalent to (k−2)(k−2−2t)≥0. For k≤2t+1 the eightfold binomial bound gives 2^E≤4·choose(n,k−2)<exp(1)·L. Monotonicity in t reduces every k from 2 through 247 to at most two evaluations. Among the passing boundary orders the minimum ratio 2^E/L is 2.870372748… at k=246,t=122. Among the failing boundary orders the maximum is 2.684018234… at k=244,t=121. The rational inequalities 27/10<exp(1)<11/4 separate all 246 cases in exact arithmetic.

This classifies the classical Spencer 1977 sufficient condition on these integral orders. The finite comparisons were executed with arbitrary-precision integers. The all-index Lean sources and finite kernel certificates are pending strict verification. The limiting value in Erdős 77 remains open.
