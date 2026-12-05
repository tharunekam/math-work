# Two exact thresholds for bounded integer perturbations of a geometric progression

Fix λ>1 and C>0. For an integer polynomial F=∑c_i X^i let w(F)=∑|c_i| and w₊(F)=∑max(c_i,0). Define

    K(λ) = min {w(F) : F≠0, F(λ)=0},
    H(λ) = min {w₊(F) : F≠0, F(λ)=F(1)=0},

with the minimum of an empty set taken as infinity. For any fixed h≥1 consider sequences of positive integers with a_n=Cλ^n+O(1), with Bₕ meaning unique unordered h-term sums on a tail. Then:

* **Every** such sequence is eventually Bₕ exactly when h<H(λ).
* **Some** such sequence is eventually Bₕ exactly when h<K(λ).
* If H(λ)≤h<K(λ), there are both an eventually Bₕ example and a bounded perturbation failing Bₕ on every tail.

All these assertions apply for every positive leading scale C. The two parameters obey H(λ)≤K(λ): from any nonzero root polynomial G, use (X^m−1)G with disjoint supports of its two copies. For transcendental λ both parameters are infinite.

## Universal success below H and a counterexample at H

For every finite k, there is δ(λ,k)>0 such that every nonzero sum of at most k signed powers on indices ≥n has magnitude at least δλ^n. The elementary proof by deleting zero subsums and compactifying the gaps from the top exponent is given in `RationalPowerOrder.md`. Thus any sufficiently late bounded-error collision between h-term sums yields a formally nonzero, exact, balanced root polynomial after cancellation. Its positive coefficient mass is at most h. This proves universal success below H.

Conversely suppose F(λ)=F(1)=0, F≠0 and w₊(F)≤h. Divide through by the coefficient gcd and choose integers t_i with ∑c_i t_i=1. For b_n=floor(Cλ^n), D_N=∑c_i b_(N+i) is a bounded integer. On infinitely many disjoint blocks define a_(N+i)=b_(N+i)−t_iD_N for the nonzero coefficients, leaving b elsewhere. Every correction is bounded independently of the block, and the corrected sums agree by construction. The two different multisets give a collision on each sufficiently late block, since all a_n are eventually strictly increasing. Pad both sides to h. This proves that the universal threshold is exactly H.

## Why K forces collisions in every bounded perturbation

Take a nonzero G=∑c_iX^i with G(λ)=0 and w(G)=K. For every bounded integer perturbation the integers d_N=∑c_i a_(N+i) form a bounded sequence. Take two equal d_N on index blocks separated by more than deg G. Moving the negative terms to the opposite sides of the equality gives exactly K terms on each side. All coefficient supports in one block are disjoint from those in the other, so its two index multisets differ. The same repeated-defect argument works arbitrarily late and for all orders h≥K by padding.

## A bounded periodic mark below K

For a signed list of powers with formally disjoint sign supports and exact sum zero, call it indecomposable if it has no nonempty proper zero subsum. For each k there are only finitely many indecomposable zero patterns of length at most k up to shifting every exponent by the same integer. Indeed, otherwise normalize each pattern by its largest exponent and pass to a fixed length and signs, with each nondecreasing exponent gap constant or tending to infinity. Since the patterns were distinct modulo shifts, at least one gap diverges. The nonempty subgroup of fixed gaps must have exact signed sum zero since the divergent terms vanish after normalization. This gives a proper zero subsum in each pattern of the subsequence, a contradiction.

Fix h<K. Any balanced zero pattern with positive and negative counts ≤h is indecomposable. If a proper zero subsum existed, the two disjoint pieces would each be nonempty zero patterns with formally disjoint sign supports; each has length at least K by its nonzero root polynomial. The original list of length ≤2h<2K cannot contain both. Thus the exponent diameters of all these balanced relations are bounded by a common integer L. If there are no such patterns at all, any bounded perturbation already works.

Otherwise choose a period T>L, a base B>2h+1, and a multiplier M>2h. Put

    a_n = floor(Cλ^n) + M B^(n mod T).

This is a bounded integer perturbation, eventually positive and strictly increasing. In a sufficiently late alleged h-term collision, the raw power sum must vanish by fixed-length separation. Its entire formally reduced coefficient pattern has diameter ≤L. The distinct exponents in it therefore have distinct residues modulo T. Its signed mark sum ∑ c_i B^(i mod T) is nonzero: at the smallest occupied residue its nonzero coefficient has magnitude at most h<B and cannot vanish modulo B. The contribution of the marks consequently has magnitude at least M, while the aggregate errors from taking floors have magnitude at most 2h. They cannot cancel. This gives an eventually Bₕ sequence for every h<K.

## A nondegenerate example at the golden ratio

At φ=(1+√5)/2, the root polynomial X²−X−1 gives K≤3, while no two nonzero signed unit terms at distinct powers can cancel and no one-term polynomial can vanish, so K=3. The balanced polynomial X³−2X²+1 gives H≤2, and H=1 would equate two distinct powers, so H=2. Thus some bounded perturbations are eventually Sidon, some are not, and none can be eventually B₃.

For a simple explicit Sidon choice take a_n=3F_n+(n mod 2), with Fibonacci numbers F₀=0,F₁=1. On the tail n≥4, equality of two pair sums implies equality of the unmarked F pair sums and equality of the parity-mark sums separately, since each mark sum is in {0,1,2}. In any nontrivial unmarked equality cancel common indices and let N be the largest remaining index. Its term appears once on its side. The opposite side must contain F_(N−1), since 2F_(N−2)<F_N on these ranks. Subtracting F_(N−1) yields F_(N−2)+F_a=F_c for the other two indices, with c≤N−1. Thus c=N−1 and a=N−3. The only underlying nontrivial pattern is therefore

    F_N+F_(N−3) = 2F_(N−1).

Its left indices have opposite parity while its right indices have equal parity. Hence their parity-mark sums differ. The original Fibonacci sequence exhibits these exact collisions on every tail. Both F_n and 3F_n+(n mod 2) are bounded perturbations of a constant times φ^n, with their respective leading constants. Rescaling the unmarked example by 3 gives a comparison at the same leading constant 3/√5.

For reduced p/q>1, one has H(p/q)=K(p/q)=p+q by `RationalPowerOrder.md`: the divisibilities of constant and leading coefficients give K≥p+q, and the mixed-sign carry argument gives H≥p+q. Thus no intermediate case remains at rational bases.
