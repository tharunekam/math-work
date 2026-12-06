# Equal square classes in the two-constant problem

WeightedConstants.md reduces a possible pair of integral constant heights to a seed u<v with (1+u²)(1+v²)(1+uv) square. Consider the case where 1+uv is square. Then 1+u² and 1+v² have the same squarefree part e>1. The negative-norm units in the order Z[√e] are the odd powers of its least unit α>1 of norm −1, in the positive real embedding. Write α=X+√(X²+1) with positive integer X and

    H_j=(α^j+(−1)^j α^(−j))/2,     H₀=1, H₁=X,
    H_{j+1}=2X H_j+H_{j−1}.

There are odd indices k<l with u=H_k and v=H_l. We prove that l>47k is necessary. More generally for each fixed L there are effectively only finitely many seeds of this type with l≤Lk, even allowing the field and both indices to vary. These results impose no absolute bound on u or v. They only address the equal-squareclass case.

## The first two ranges

Put n=(k+l)/2 and m₀=(l−k)/2, which have opposite parity. Direct multiplication gives 1+uv=H_n²−H_{m₀}² for even n, and 1+uv=H_n²−H_{m₀}²+2 for odd n. If l≤3k, then n≥2m₀ and H_n≥H_{2m₀}=2H_{m₀}²−(−1)^{m₀}. In the odd-n case m₀ is even and at least two, with H_{m₀}≥3. In both cases 1+uv lies strictly between (H_n−1)² and H_n².

If 3k<l≤7k, put m=n−2k so 1≤m≤2k, and S=2H_n−H_m. The product-to-sum formula for H gives

    4(1+uv)−S² = 4H_k²+4−H_m²         for even n,
                  4−4H_k²−H_m²         for odd n.

For even n, 4H_k²+4 lies strictly between (2H_k)² and (2H_k+1)². For odd n the difference is negative. Since 2m≤n and 2k<n, H_m²≤(H_n+1)/2 and H_{2k}≤H_n/2. Using H_{2k}=2H_k²+1 gives an absolute difference at most (3H_n+5)/2, strictly below 2S−1 (H_n≥7 and 2H_m≤H_n). This excludes a square.

## A uniform gap for bounded index ratios

Take l>7k and write n=2kJ+t with 0≤t<2k and J≥2. Set K=α^k, σ=(−1)^n, and let c_i be the Taylor coefficients of √(1−z). Thus c₀=1, c_i<0 for i≥1, and the sum of their absolute values is 2. For 1≤i the ratio |c_{i+1}/c_i|=(2i−1)/(2i+2). Directly from the Laurent expression for the product,

    Q=2√(1+uv)=α^n√(1−K⁻²)+E,      0<E<3α^(−n).

Indeed the additional term under the radical, before multiplication by α^n, is α^(−2n)(4−α^(k−l)+α^(−2n)); K≥1+√2. Fix an integer P with n≤2kP. Let d be the common denominator of c₀,…,c_P. For a square candidate Q is integral. Each weighted trace c_i(α^h+(−1)^hα^(−h)) of an integral power therefore belongs to the lattice (1/d)Z for 0≤i≤P.

**Near a multiple of 2k.** If t≤k/2 or t≥3k/2, choose j=J or J+1 so that m=n−2kj has |m|≤k/2. Subtract from Q all weighted traces with i<j and h=n−2ki; call the result B. Truncating after c_j yields

    |B−c_j α^m| ≤ 6α^(−2k+|m|).

The remaining Taylor terms contribute at most α^(m−2k), the conjugates of earlier powers at most 2α^(−m−2k), and E at most 3α^(−n). If m≠0, α^m is irrational: its conjugate has a different absolute value. The nonzero algebraic integer d(B−c_j α^m) has integer norm. The conjugate factor before multiplication by d has absolute value at most 8α^|m|. Consequently 1≤48d²α^(−2k+2|m|)≤48d²/K.

If m=0, take the term c_j as an ordinary rational number. Subtracting it and the previous weighted traces leaves

    (c_{j+1}−c_{j−1})K⁻² + error,        |error|≤6K⁻⁴.

Here σ=1 and n≥4k. The coefficient is strictly positive for j≥2. For K² larger than both 6/(c_{j+1}−c_{j−1}) and 4d the result is strictly between 0 and 1/d, impossible in the lattice.

**Between multiples.** Suppose k/2<t<3k/2. Use the weighted traces through J. The two leading terms of the resulting error are

    −σ c_J α^(−t) + c_{J+1} α^(t−2k).

The remaining absolute error is at most 6K⁻²(α^(−t)+α^(t−2k)), by the same Taylor and conjugate tails. Put a_i=|c_i| and η_J=min((a_J−a_{J+1})/2,a_{J+1}/2). If the signs agree the displayed terms have absolute sum at least η_J(α^(−t)+α^(t−2k)). For opposite signs, their ratio is (a_{J+1}/a_J)α^{2(t−k)}. When t≤k the same lower bound follows by a_J−a_{J+1}>0. For t≥k+1 use a_{J+1}/a_J≥1/2 for J≥2 and α²≥(1+√2)²>5, giving the bound again. If K²>6/η_J, the full error is nonzero. Its absolute value is less than 6K^(−1/2), or less than 6/K for k=1 since then t=1. The lattice therefore rules out K>36d², or K>6d in the k=1 middle case. When k=1 the near case has m=0.

All the constants here are computable from P. The bounds give an effective upper bound on α^k for any fixed l/k≤4P−1. Since α≥1+√2 and α>2X, this leaves finitely many integer choices of X,k,l. In particular an infinite sequence of distinct equal-squareclass seeds must have unbounded ratio, with only finitely many below each fixed ratio threshold.

## Completing all ratios through 47

For P=12, d=4194304. The exact coefficient check in the source verifies 6/η_J<500² for the possible middle indices 2≤J≤11, and 6/(c_{j+1}−c_{j−1})<500² for 2≤j≤12. Thus only K≤48d² or, if k=1, K≤6d can remain. This enumeration includes all X≥1 with (2X)^k within the bound. It includes some α that need not be fundamental. For the larger X ranges the code sieves by necessary quadratic residues of 1+H_k(X)H_l(X) modulo primes through 251 and tests every survivor with integer square roots. The smaller X ranges receive direct integer recurrence and square-root checks. All 254,574,400 bounded index/parameter choices were covered, with zero hits. Since l≤7k was excluded directly, l≤47k is completely excluded over every field and every height.

An explicit uniform growth condition follows without the numerical cutoff. Take P=ceil((k+l)/(4k)) and d=2^(2P−1), using c_j=−Catalan(j−1)/2^(2j−1). For the middle cases η_J≥1/(2d), and for the central ones c_{j+1}−c_{j−1}≥1/(4d). Thus the common bound K≤48d² applies. Since 48d²=12·16^P<384·2^(l/k) and K=u+√(u²+1)>2u, every equal-squareclass seed satisfies l/k>max(47, log₂(u/192)).
