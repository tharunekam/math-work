# An independent certificate for all five positive inputs on (1,55,276)

Petričević's example has exactly five positive inputs, namely 4, 8, 17, 89 and 4870844. Dujella's original MathOverflow question records a prior Magma confirmation. The present proof gives a separately reproducible certificate by squareclass descent and elementary interval arithmetic after an explicit theorem on logarithms. This settles this specialization only.

Use the full two-descent in integral_classes.py and its associated local congruences. The possible squarefree parts (d,f,g) of (1+x,1+55x,1+276x) are (10,34,85), (1,1,1), (5,221,1105) and (2,26,13). Write 1+x = d u². For each of a = 55,276, write e = f,g respectively, D = squarefree(a d e), and N = a d (a−1). Multiplying a d u²−e v² = a−1 by a d gives U²−D V² = N, with U = a d u and V a nonnegative integer. Set α = U + V√D.

The program exhibits a positive unit ε = E + F√D of norm one. Scale α by a power of ε into the symmetric interval [√(N/ε),√(Nε)]. A reduced representative γ = H + J√D has positive conjugate and |J|² ≤ N(E−1)/(2D). The program enumerates every such J including both signs and verifies H² = N + D J². Every original α equals γ ε^m with m ≥ 0 since α ≥ √N. The two legs of the four classes give 32, 72, 24 and 24 pairs of representatives.

Use β, η, δ, n for the second leg and put b = 55, c = 276. The equalities α+N/α = 2bdu and β+N'/β = 2cdu give |Λ| < 2/u² for Λ = cα/(bβ)−1. The two squarefree discriminants are different in each pair, so the degree is four. The norm of cα/(bβ) is [c(b−1)/(b(c−1))]², which differs from one. Hence Λ is nonzero.

Matveev's positive-real-field theorem applies to cγ/(bδ), ε and η with exponents 1,m,−n. Use B = max(3,m,n). Both units are less than 2×10¹³, both norms less than 10⁶, and each conjugate of each reduced representative is between 10⁻⁷ and 10¹⁰. The first number is an algebraic integer cγδ' divided by b N' < 10⁸. Its numerator has all conjugates below 10²³. Therefore 1000 exceeds each of four times the absolute logarithmic height, the absolute real logarithm and 0.16 for all three numbers. Matveev gives log|Λ| > −10²³ (1 + log B). Also α ≤ 2bdu and β ≤ 2cdu, so if B ≥ 4 then u > 2ᴮ/10¹¹. Comparing the bounds gives B < 10⁵⁰, since the quotient B/(1+log B) increases for B > 1.

Let τ = log ε / log η and μ = log(cγ/(bδ))/log η. For each pair the packet gives integers p,q,k with 0 < q < 10¹¹⁵, k nearest to qμ, and |qμ−k| − 10⁵⁰ |qτ−p| > 1/1000. It follows by the triangle inequality that |mτ−n+μ| > 10⁻¹¹⁸. For u ≥ 2, |log(1+Λ)| < 4/u² and log η > 1, proving u² < 4×10¹¹⁸. Thus every positive input is below 10¹²⁰. The independent exhaustive Pell projection through 10¹⁰⁰⁰ returns exactly the five stated positive inputs.

exact_log.py uses outward-rounded rational intervals only. For a reduced argument 1 ≤ y ≤ 2 it sums the odd atanh series at z = (y−1)/(y+1) through 224 terms and bounds the positive remainder by three times the next unsummed power. Binary rescaling handles general arguments. Integer square roots enclose every quadratic irrational. No floating-point logarithm is needed.

Run python integral_classes.py, python project_fiber.py 4 1000 and python global_t4.py from the published special-fibers directory.

Sources: https://mathoverflow.net/questions/511399/how-often-can-an1bn1cn1-be-a-square and Theorem 4 in https://www.maths.tcd.ie/EMIS/journals/JIS/VOL17/Bravo/luca37.pdf .
