# Dyadic scale comparison after removing expanding physical light-cone borders

For the stationary singleton center c(t), write N=2^k. With o(N) exceptions among 0≤t<N, c(t+N) XOR c(t+2N) is exactly the XOR of two strict-interior adjacent-pair corrections. The two corrections omit the *same number of spatial diagonals* from each side, which may grow separately as (5−o(1))k on the left and (5/3−o(1))k on the right. Their respective source times, supports and Green weights still depend on N. This is an exact identity on most t. An estimate involving signs or the distribution of these two interior terms has not been proved.

## Periodic source on one moving line

Use P=1+X+X² and the Green rows [X^h]P^d. On the right the r-th pair counted from the outer edge sits at j=s−1−r, with binary value b(s). For the source age s=t+u, use h=N+t−a, a=r+2. The left shell j=−s+r instead has the reflected exponent h=N+t−a, a=r+1. This is valid even for zero coefficients outside the row. Suppose b(s+ρ)=b(s) for s≥T, where the power of two ρ divides N. The contribution of either shell is

    Σ_{u=0}^{N−1} b(t+u) [X^(N+t−a)Y^u](Y+P)^(N−1).

Work over F₂ modulo Y^ρ−1. Frobenius gives

    (Y+P)^(N−1) ≡ (Y+P)^(ρ−1) X^(N−ρ) Σ_{v=0}^{N/ρ−1} X^(ρv).

Indeed each set binary digit of N−ρ contributes 1+P^(2^i)=(X+X²)^(2^i). For t≥max(T,ρ+a) and t≤N−2ρ, every exponent h=0,...,2ρ−2 of the small polynomial congruent to t−a modulo ρ has an allowed v since 0≤t+ρ−a−h≤N−ρ. Therefore the entire large-shell parity is exactly

    Σ_{u=0}^{ρ−1} b(t+u) Σ_{0≤h≤2ρ−2, h≡t−a (mod ρ)} [X^h]P^(ρ−1−u).

The displayed value depends just on t mod ρ and the settled shell phase. It has the same value for **all larger dyadic scales** subject to the same inequalities. No Fourier decay or randomness of an edge is needed.

## Three right-prefix doublings in five depths

For the right light-cone columns R_j(t)=x(t,t−j), set R_−1=R_−2=0. The update reads R_j(t+1)=R_j(t) XOR (R_(j−1)(t) OR R_(j−2)(t)). Starting with the black right edge R_0=1, the whole prefix through j has a pure power-of-two period P_j. From an old prefix period p, the next column obeys R_j(t+p)=R_j(t) XOR e for all t, where e is the parity of its driver over one p-block. In particular its joint prefix least period holds or doubles (a jump). The complementary halves on a jump, the elementary summation criterion and right diagonal periodicity are classical. See Stephen Wolfram, *A New Kind of Science*, p. 871, https://www.wolframscience.com/nks/notes-2-1--rule-30/ and Michael Brunnbauer, *Diagonals in elementary cellular automaton 30*, 2019, https://brunni.de/findings30/. We use joint prefix periods, so single-column least-period monotonicity is not required.

Start any block with old period p≥4. Three consecutive jumps A,B,C are impossible. A has complementary p-halves and period 2p. B has complementary 2p-halves. The parity of B OR A on 4p times, pairing t,t+2p, equals the number of zeros of A in 2p times, namely p, an even number. Thus C cannot jump.

The only remaining length-five binary jump pattern with four ones and no three in a row is 11011. Call the rows A,B,C,D,E, and suppose they have this pattern. Their prefix periods would be 2p,4p,4p,8p,16p. Define Δ(t)=C(t+2p) XOR C(t). The evolution gives

    Δ(t+1) XOR Δ(t) = NOT A(t),

since B's two halves complement and A has period 2p. Hence the parity of C on its full 4p block is Σ_{t<2p} Δ(t) = Σ_{u<p} NOT A(2u). Pairing u,u+p/2 leaves p/2 modulo two, hence zero because 4 divides p. On the other hand the parity of D OR C across 8p steps, pairing t,t+4p, is exactly the number of zeros of C over 4p steps, also even. This prevents E from jumping. Thus at most three of the next five steps can jump whenever P_j≥4. The singleton has P_3=4 by its first few bits, so P_j≤C·2^(3j/5) with absolute C (e.g. C=16) at every j.

## Two growing edge strips, one actual-center comparison

On the left, the W383 five-step clock bound and common prefix settling imply that the first 5u+1 physical columns have a joint period dividing 2^u from absolute time (5u+2)2^u onward. The padded variables have two white columns at indices 0,1 and physical offset r at index r+2. Use r≤5u (at most 5u adjacent pairs, r=0,...,5u−1) so both pair cells belong to the covered prefix. Lean sources: left-edge/PrefixBound.lean and left-edge/ClockSpacing.lean, in particular prefix_bound and five_power_bound. Their time indices concern the real singleton moving frame. On the right, the previous estimate covers the first v adjacent pair shells by a period dividing 16·2^ceil(3v/5), from time zero.

Choose u=max(0,k−ceil(3 log₂(k+2))−8) and v=floor(5u/3). Both sides then have a common dyadic period ρ≤32·2^u. Choose the beginning cutoff T=max((5u+2)2^u,ρ+5u+3,v+5u+3) and the end cutoff N−2ρ. The two sets of shells cannot overlap in this range, even at the earliest source time t. The missed t-count is O(k·2^u+k)=O(N/k²+k)=o(N). The four source sums from the left and right shells at scales N,2N cancel in pairs, shell by shell. The two homogeneous terms are both c(t) by the genuine singleton exterior. Only the two interior corrections remain. In particular every mollified correlation of c(t+N) and c(t+2N) with arbitrary signs bounded by one can replace their product of signs by the sign of the paired-interior parity, at additive cost at most twice the number of exceptional t. Precise sign convention is (-1) to the XOR, equal to the product of the two signed bits under either common centered sign convention.

The adjacent program constructs physical singleton rows and the whole finite trinomial Green rows independently of the torus formula. It checks six widths, three scale pairs and the cyclic prediction term by term. This is a finite verification of the displayed comparison alongside its mathematical proof. No kernel or stationary-frequency conclusion is inferred from the samples.
