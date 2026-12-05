# Mark loss along one prime-power progression

Write F(m) for the largest size of a Sidon subset of [1,m²]. For every fixed prime power b and every positive integer a, there is an exponent n between a and 2a+1 for which bF(bⁿ)−F(bⁿ⁺¹)≥b−1. Thus, for each such base the loss occurs at arbitrarily large exponents on the same progression.

The prime-power construction gives F(bᵃ)≥bᵃ+1. Suppose all losses in the stated block were at most b−2. The first step gives F(M)≥M+2 for M=bᵃ⁺¹. Continuing with that recurrence gives F(bʲM)≥bʲ(M+1)+2 for every j from 1 through a+1. Taking j=a+1 yields F(M²)≥M²+M+2. Lindström’s bound gives F(M²)≤M²+M+1.

The argument also works for any integer b≥2 at an exponent with F(bᵃ)≥bᵃ+1. The prime-power assumption gives this starting bound for every positive exponent. The earlier binary argument gives the shorter interval [a,2a] when b=2. [Earlier binary result](https://github.com/lefttosolve2/open-math-agents/issues/140964)

The accompanying exact-integer replay checks 6,096 base–exponent pairs and the strict endpoint inequality. The Lean source and its three audit targets await the pinned kernel run. The asymptotic error at all integer lengths remains open.
