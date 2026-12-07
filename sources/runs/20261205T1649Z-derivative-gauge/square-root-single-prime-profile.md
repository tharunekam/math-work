# Single-prime form of every conditional square-root-scale profile

Let E_Q={Y∈y+I/Q²}, with I a fixed bounded interval of positive length and the full log Euler law having finite positive derivative D at y. Use P_Q^*=P(·|E_Q). Let N_Q=Σ_p B_p δ_{p/Q} on (0,∞) and T_Q(u)=Q Σ_{p>uQ} B_p log(p/(p−1)) for fixed u>0. The estimates below are consequences of square-root-cutoff-tail-sieve.md, blob e58d69087a2315cf5c9e855d0a3a379286541132.

Under P_Q^*, every sequence Q→∞ has a subsequence on which N_Q converges in law vaguely to a point measure supported on configurations of at most one point. Write V for that point when it exists. At every finite set of u with P(V=u)=0 the corresponding T_Q(u) converge jointly to

    1_{V exists, V>u}/V,

with value zero on the empty configuration. Every such subsequential joint limit is of this form; the distribution of V is undetermined.

Indeed, for 0<a<b, use the preceding paper's two-large-jump bound at cutoff q=⌊aQ/2⌋, comparable to Q at fixed a. All p∈[aQ,bQ] have q log(p/(p−1))≥a/(3b) eventually. Since Q^{-2}≍q^{-2}, the joint event N_Q([a,b])≥2 and E_Q has probability O_{a,b,I,y}(Q^{-2}/log Q). Meanwhile P(E_Q)∼D|I|/Q². The counts on compact sets are thus tight and the random locally finite measures are tight in the vague topology (use a countable nested exhaustion of compact intervals, increasing the allowable count separately on each to cover any finite initial part of the sequence). The set of point measures with ≥2 points in an open interval is open in this topology. Portmanteau on every relatively compact interval with rational endpoints proves the at-most-one conclusion for each subsequential limit, including atoms with multiplicity.

It remains to rule out a diffuse contribution from primes with p/Q→∞. Fix ε>0, take B>4/ε and set q=⌊BQ⌋. On E_Q and T_Q(B)≥ε, the parent offset v=q(y−Y_q) is at least Bε/2 for large Q. The conditional tail interval at this offset has size |I|q/Q² and lower endpoint v+O_I(q/Q²). The elementary upper bound with k=c=1 of the preceding paper is uniform for these offsets. For ℓ≤v<ℓ+1 the prefix probability is O_y((ℓ+2)/q). Hence, with constants independent of fixed B,

    limsup_{Q→∞} P_Q^*(T_Q(B)≥ε)
         ≪_{I,y,D} (1+B^{-2})/log(2+B²)
                     · Σ_{ℓ≥Bε/2−2} (ℓ+2) exp(−ℓ/2).

The right side vanishes as B→∞. On the fixed band uQ<p≤BQ the weight Q log(p/(p−1)) tends uniformly to (p/Q)^{-1}, and its integral against N_Q converges jointly at continuity endpoints. Choose B→∞ avoiding atoms of V and use the tail estimate. This proves the stated profile limit.

A direct corollary, without any continuity assumption on u, is

    T_Q(u) − Q max_{p>uQ, B_p=1} log(p/(p−1)) → 0

in P_Q^* probability. For fixed B>u, with probability 1−o(1) at most one selected prime lies in (uQ,BQ]. Everything beyond it contributes at most T_Q(B) to this difference, whether or not the compact band has a mark. The result follows from the preceding uniform tail estimate. The maximum exists almost surely by divergence of the prime reciprocal series and discreteness of the primes. No statement here asserts that the surviving possible point has positive probability or that a finite positive derivative exists.