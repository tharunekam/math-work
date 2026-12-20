# One Sidon set with square-root peaks approaching 1/√2

Fix a finite Sidon prefix P⊆[1,B] and any nondecreasing unbounded integer function g. There is a single infinite Sidon set A that agrees exactly with P up to B. Write C(N)=|A∩[1,N]|. For all sufficiently large N,

    N ≤ 2048 (g(N)+2)² C(N)⁴.

For any lower bounds on K and N, there exist a K and a cutoff N above those bounds for which

    (K−1)² N ≤ 2 K² C(N)².

Consequently limsup C(N)/√N ≥ 1/√2 on this one set. The construction allows g to diverge arbitrarily slowly. The earlier fixed-K result supplies a uniform fourth-power constant and a separate set for each K. The adaptive theorem obtains all the peak constants on one set with the displayed square of the prescribed growth allowance.

At a stage with cap D, take K=g(D)+2, then choose a Bertrand prime between K(D+1) and 2K(D+1). Removing at most D forbidden differences from the translated Ruzsa block preserves the previous prefix exactly. The next cap is 2p² and its count c satisfies (K−1)p≤Kc. For D≤N below the next cap, the point count at D gives D≤8C(N)² once past the first stage. The following prime is at most 32(g(D)+2)C(N)². Monotonicity of g bounds that factor at N, giving the all-cutoff estimate. Both the stage caps and g on them are unbounded.

The executable replay uses four distinct unbounded profiles and four initial seeds. It expands every unordered sum in each constructed finite set, checks exact prefix agreement, the peak inequality at both stage caps, and the fourth-power inequality at every integer cutoff via constant-count plateaus. The new Lean theorem and axiom print are in InfiniteNearSquareSidon.lean. The unrestricted Erdős 39 density statement remains open.
