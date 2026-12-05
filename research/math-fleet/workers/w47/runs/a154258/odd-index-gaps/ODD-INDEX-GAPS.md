# Consecutive admissible Fibonacci shifts around odd-indexed Fibonacci numbers

For every integer k at least three, put C=F_(2k+1). In the set of all F_s+F_t² with indices at least two and at least one odd Fibonacci summand before squaring, consecutive elements are

    L = F_(2k-2) + F_(k+1)^2 = C-F_(k-2)^2
    U = C+1.

The open interval (L,U) has exactly F_(k-2)^2 missing integer shifts. The bound applies even to sums with no parity restriction. Both endpoints satisfy the original parity restriction.

Write C=F_k²+F_(k+1)² by the Fibonacci doubling identity. F_k²−F_(k−2)²=F_(2k−2) follows by subtracting squares and using F_(k−1)(F_k+F_(k−2))=F_(2k−2). A second exact identity is L−F_(2k)−F_k²=F_k F_(k−3), which is nonnegative.

If t≥k+2 then F_t²≥(F_k+F_(k+1))²>C. At t=k+1, an index s≤2k−2 gives a shift at most L. An index s≥2k−1 gives a sum above C because F_(2k−1)=F_k²+F_(k−1)²>F_k². Finally suppose t≤k. If s≤2k then the shift is at most F_(2k)+F_k²≤L. If s≥2k+1 then the shift is at least C+1. These ranges exhaust all indices.

L uses indices 2k−2 and k+1. They cannot both be multiples of three, and F_n is even precisely when three divides n. U uses indices 2k+1 and 2, with F_2=1. The Lean source uses j=k−3 to avoid truncated index arithmetic. Its kernel verification is pending. Independent integer arithmetic checked both exact identities and all 3377276 sampled index pairs over the 168 consecutive values 3≤k≤170.
