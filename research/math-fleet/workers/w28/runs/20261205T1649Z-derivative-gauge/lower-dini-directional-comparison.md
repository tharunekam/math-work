# Directional lower Dini derivatives without a one-sided derivative hypothesis

Let F denote the limiting CDF of the ordinary Euler ratio. With an absolute constant c>0, at every 0<x<1,

liminf_{h↓0} (F(x)−F(x−h))/h ≥ c liminf_{h↓0} (F(x+h)−F(x))/h.

Both sides are allowed to be infinite. Thus infinite lower right slope implies the ordinary extended derivative is +∞. Zero lower left slope implies zero lower right slope. No upper bound or one-sided differentiability is assumed. The comparison does not decide the finite positive derivative question.

## A window argument with an adaptive upper cutoff

Use Y=−log X=Σ_p B_p w(p), w(p)=log(p/(p−1)), with independent Bernoulli probabilities 1/p. Write y=−log x, μ=Law(Y), R(t)=μ([y−t,y]) for t≥0, H=1/h and E={y≤Y≤y+h}. The law is atomless. We prove that liminf μ(E)/h dominates a positive absolute multiple of liminf R(t)/t. Passing between X and Y reverses the sides, with the same factor x relating both slopes.

Fix a₂=3/4 and a₁=7/8. For h^a₁≤v≤h^a₂ let

J(v)=(1/log H) ∫_[0,v] dR(t)/(h+t).

If the lower slope is positive, take any finite m>0 strictly below it. Then R(t)≥mt at all sufficiently small scales. Integration by parts gives J(v)≥m log(1+v/h)/log H≥m(1−a₁). The same bound applies with arbitrary m if the lower slope is infinite. The case of zero lower slope follows by nonnegativity.

Choose the band width v to satisfy J(4v)≤K J(v), with an absolute K. Start at h^a₁ and multiply by 4 until just below h^a₂. There are ((a₁−a₂)/log 4)log H+O(1) steps. If all fail, J grows from ≥m(1−a₁) beyond H/log H, its absolute upper bound. For example any K>4^(1/(a₁−a₂)) works for all sufficiently large H depending on m.

## First and second moments

Let B be the primes with h/2≤w(p)≤2v, o_p=1/(p−1), and N=Σ_{p∈B} B_p. Uniformly in these v, Σ_{p∈B}o_p=O(1) by Mertens. We prove with absolute positive constants

E[N 1_E]/h ≥ c₀ J(v)−C v J(4v),
E[(N)_2 1_E]/h ≤ C J(4v),    (N)_2=N(N−1).

For a residual t=y−Y∈[0,v], every prime jump w∈[t+h/2,t+h] lies in B and places the outcome in E. Uniformly the sum of its prime odds is ≫h/((h+t)log H). The corresponding upper bound holds for any window of jump lengths O(h) restricted to w≍h+t, including an interval clipped by the band endpoints. For the upper bound cover such an interval by a bounded number of full comparable ones if clipping makes it shorter. Indeed the inverse p=(1−e^(−w))^(−1) is ≍(h+t)^(−1) there and its derivative in absolute value is ≍p². An interval of length comparable to h corresponds to length ≍hp². Where p≍H this can be estimated by the ordinary PNT or partition into shorter permissible intervals. Elsewhere p≳H^(3/4), and the exponent relation hp²≫p^(17/30+ε) holds with a fixed margin (2−1/(3/4)=2/3). Guth–Maynard Corollary 1.3 supplies the uniform PNT estimate. Intervals longer than the permitted upper endpoint are partitioned into comparable admissible intervals. On these prime ranges log p≍log H. [Guth and Maynard, Corollary 1.3](https://arxiv.org/abs/2405.20552).

Prime insertion with freely sampled bits gives Σ_p o_p Pr(Y+w(p)∈[y,y+h]), which by the lower bound on [0,v] is ≥c₀ h J(v). To obtain the actual first moment we must require B_p=0 before insertion. The error is at most Σ_p o_p² Pr(Y+2w(p)∈[y,y+h]) by a second insertion of that bit. Since 2w(p)≥h, the sampled residual t lies in [0,4v]. In a contributing term w(p)≍h+t, and 2w(p) lies in an interval of length h. Apply the preceding upper bound and max_B o_p=O(v) to see the error is ≤C v h J(4v).

For the ordered second factorial moment, dropping the absent-bit restrictions after deleting the two marks gives an upper bound by Σ_{p,q∈B} o_p o_q Pr(Y+w(p)+w(q)∈[y,y+h]). The two jumps sum to at least h and at most 4v, so t∈[0,4v]. Distinguish the larger jump w(p); ordered pairs cost at most a factor of two. With q and t fixed, w(p) belongs to an interval of length h, and its activity implies (t+h)/4≤w(p)≤t+h. Consequently its total odds are O(h/((h+t)log H)). Sum the bounded q odds and integrate over residuals. This proves the claimed second-moment bound, including the harmless freely repeated indices.

For our choice of v, the first moment A≥(c₀/2)h J(v) for small h, and the second factorial moment B'≤CK h J(v). Cauchy–Schwarz gives μ(E)≥A²/(A+B'). The right side is increasing in A and decreasing in B', so μ(E)≥c₁ h J(v) with an absolute c₁>0. In particular μ(E)/h≥c₁(1−a₁)m for every sufficiently small h. Let m tend to the lower slope. This proves the theorem.
