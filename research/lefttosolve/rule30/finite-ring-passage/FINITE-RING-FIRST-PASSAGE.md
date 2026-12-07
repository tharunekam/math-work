# Exact first-passage counts on every finite Rule 30 ring

Choose one of the 2ⁿ labeled binary initial configurations on a ring of n≥1 sites. Observe the fixed site 0, including the initial time. Write A(n,h) for the number whose first black center bit occurs at step h, and use h=∞ when it never occurs. Define the exceptional index j(n) as n/2 for even n and the least odd integer at least (n+1)/2 for odd n.

For every 0≤h<n,
$$A(n,h)=2^{n-h-1}-[h=j(n)].$$
At h=n the count is one for odd n≥5 and zero otherwise. All finite times h>n have count zero. At infinity the count is one for odd n and two for even n. Thus the maximum finite waiting time is n for odd n≥5 and n−1 for even n≥4.

## Spatial input for a finite temporal trace

The zero-trace template is due to David Condrey, *Finite Configurations Cannot Generate a Constant Trace in Rule 30*, [arXiv:2609.09431](https://arxiv.org/abs/2609.09431). W383’s native FiniteWhiteFiber.white_iff adds the finite converse to the earlier finite necessity. For a white center whose first eastern black lies at distance d≥1, define p_d(i) to be zero at west depths 0≤i<d, one at i=d, and the parity of i for i>d. There are k consecutive white center observations exactly when each initial bit at west offset i equals p_d(i), 0≤i<k. The all-white ring is stationary. The ring calculus below applies this finite fiber to labeled cyclic words. The Wolfram sponsor project separately provides the periodic lift and a finite comparison to the infinite one-black-seed orbit in its FiniteRings module.

## Counting overlapping coordinates

Let S(n,k) count configurations with k initial white center observations, for 1≤k≤n. Besides the all-white row, group by eastern distance d∈[1,n−1]. Choosing d pins the east block 0,…,d. The template adds west sites −1,…,−(k−1). For 1≤d≤n−k the blocks share just the center, hence they leave n−d−k unconstrained bits. Summing gives 2^{n−k}−1, including the empty sum for k=n. The all-white row raises this to 2^{n−k}.

For d>n−k the two blocks overlap and together cover the whole ring. Such a d gives exactly one configuration if compatible. Put ℓ=n−d. The east black requires p_d(ℓ)=1; all remaining overlapped eastern sites require p_d(i)=0 for ℓ<i<k. Thus ℓ must equal the last index with a one in the k-bit template prefix. As the first one occurs at d, we must have d≤ℓ≤k−1.

If ℓ>d, it must be the largest odd integer below k, and its value gives the unique d=n−ℓ whenever this largest odd exceeds n/2. For odd n this is the only case. For even n there is also the possibility d=ℓ=n/2. It works from k=d+1 until the first odd index greater than d enters the prefix. Its validity ends exactly when the solution ℓ>d starts. Consequently
$$S(n,k)=2^{n-k}+[k>j(n)].$$
The adjacent differences S(n,h)−S(n,h+1), with S(n,0)=2ⁿ, give the formula for A(n,h) through h=n−1.

When n is even, the nonzero row surviving through k=n is the alternating checkerboard with white center. This row is fixed. For n=2 it is the d=ℓ=1 case; at all larger even sizes the same row is the d=1 case with ℓ=n−1. For odd n≥5 the extra row at k=n has d=2, with ℓ=n−2. At offset n the bit is the original white center, but its template prediction is one because n is odd. This row therefore first turns black exactly at step n. At n=1 and n=3 there is no extra row at k=n. This accounts for every time and the two possible infinite cases.

## First white observation

Let W(n,h) count configurations whose first white center occurs at step h. The dual finite template when the center starts black is simply the westward checkerboard, independent of the eastern row. To see this, all black observations keep the center’s OR input equal to one, hence its immediately western neighbor must remain white. The same inward reconstruction determines one additional western checkerboard bit for each observation; conversely that finite fixed checkerboard segment propagates one cell less in width per step, with the black center masking its eastern neighbor. Equivalently, compare with the full checkerboard and propagate the first western discrepancy eastward using left-permutivity. Thus k consecutive black observations prescribe exactly k bits for k≤n. It follows that W(n,h)=2^{n−h−1} at every 0≤h<n. The unique fully matched word first turns white at time n for odd n; for even n it remains forever black. No other times occur. This uses the complementary checkerboard fiber in Condrey’s paper.

## Verification scope

The accompanying independent replay checks the two first-color hitting distributions by direct circular bit evolution on each of the 524,286 complete labeled inputs at 1≤n≤18. It also checks the first-black template predictions separately for every one of these inputs. The finite native Lean fiber and gap lemmas and the purely combinatorial all-n derivation have separate verification scopes. These counts concern all labeled initial rows on a finite ring with uniform counting measure. No asymptotic center frequency for the infinite singleton seed is asserted.
