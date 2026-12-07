# Dependence of adjacent rank-shell intensities

Let a_1<...<a_N be integer B₃ sites satisfying a_i−a_1≤Di³. Write F_A(θ)=Σ_(a∈A) exp(2πiaθ) for θ uniform on the unit circle. There is one finite quantizer depending only on D such that the intensities of any k consecutive sufficiently large dyadic rank shells have relative entropy at least (k−1)r³/18432 from the product of their individual quantized laws, where r=1/(6144 max(1,D)). Here relative entropy uses natural logarithms. This finite assertion holds for each individual row.

Take consecutive shells A,B of ranks n<i≤2n and 2n<i≤4n. Their sizes are n and 2n. Put U=|F_A|²/n and V=|F_B|²/(2n). Unique sums with two A slots and one B slot give E[U²V]=2−1/n. Sidon uniqueness gives EU²=2−1/n and EV=1, and B₃ gives EU³≤6. Also EV²≤2. In particular the full unbounded mixed moment agrees exactly with its value under independent marginals.

All these sites occupy an interval of integer length L≤64Dn³. Shifting its lower endpoint to zero, every phase on |θ|≤1/(6L) has real part ≥1/2. Thus the contribution of this arc to E[U²V] is at least n³/(96L)≥r. Put K=ceil(80/r) and take n≥4K. The truncated product min(U,K)² min(V,K) contributes at most K³/(3L) on the arc. This is at most one half of the lower bound n³/(96L). Therefore its joint expectation is at most 2−1/n−r/2.

The finite quantizer takes a nonnegative intensity t to b(t)=(K/M)floor(M min(t,K)/K) with M=ceil(80K³/r). Each rank shell uses the same map. Under the independent product of marginals Q,
E_Q[min(U,K)² min(V,K)]≥2−1/n−10/K. Indeed EU² 1_(U>K)≤6/K and EV 1_(V>K)≤2/K. Rounding lowers the product by at most 3K³/M pointwise. Consequently for X=b(U)² b(V), E_Q X−E_P X≥r/2−10/K−3K³/M≥27r/80>r/4, where P is the joint quantized law.

For Q-supported points put s=(1−P/Q)_+. Hölder gives (E_Q X−E_P X)³≤(E_Q X^(3/2))² E_Q s³. Because Q is a product, E_Q X^(3/2)≤EU³ EV^(3/2)≤6√2. Pointwise s³≤4(1−√(P/Q))². The integrated squared Hellinger distance is ≤D_KL(P∥Q), for example by Jensen applied to the affinity. Hence D_KL(P∥Q)≥r³/18432. No independence between different adjacent pairs is assumed. For any k successive large shells the chain rule gives the total correlation Σ_i H(b(U_i))−H((b(U_i))_i) as the sum over i≥2 of mutual informations with all previous shells. Each summand dominates its mutual information with the immediately preceding shell by data processing. This proves the stated linear bound.

Only the rank containment and the exact B₃ formulas were used. The signed deficit in the bounded observable is compatible with the exact sixth moment on the full circle because the excluded principal arc contains large intensities. A model with linear total correlation can satisfy this entropy test; the test supplies a necessary condition on any bounded-cubic row.

