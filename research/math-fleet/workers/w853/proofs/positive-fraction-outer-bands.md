# Permuting a positive fraction of the farthest bands

Let D be the n by n matrix D(i,j)=|i−j|. Let f fix 0 and every band below n−K, and arbitrarily permute the K weights n−K,…,n−1. If 8192 K ≤ n and f is nonidentity on the bands, then

    per(f(|i−j|)) > per(D).

The width K may grow linearly with n. This answers a special case of Stefano Spezia's A085807 minimum problem. Other permutations remain open. Indices in this proof run from 1 to n. The n with a nonidentity allowed permutation have K≥2.

### Two-edge insertion

Interpolate by A(t)=(1−t)D+t f(D) entrywise for 0≤t≤1. Every entry is in [0,n], and every entry at distance at least n/8 has weight at least n/8. Indeed each changed band belongs to [n−K,n−1], and both of its endpoint weights are in that interval. For each i,j let C(i,j) be the permanent after deleting row i and column j, evaluated at the same t.

Fix any one such minor B, of order n−1, and consider a row u and column v of B. Then

    per(B without u and v) ≤ 256 per(B)/n².                 (1)

In a positive matching σ of the smaller minor, at least n/4 edges r→σ(r) satisfy both |u−σ(r)|≥n/8 and |r−v|≥n/8. For each condition, fewer than n/4+1 indices fail. Among n−2 choices there remain at least n/2−4≥n/4. Replace r→σ(r) by u→σ(r) and r→v. Relative to the smaller matching its weight is multiplied by at least (n/8)²/n=n/64. Given the new matching, r is the preimage of v, and its previous image is the new image of u. Thus each new matching is counted only once. Summing proves (1). A zero-weight smaller matching contributes nothing. All single-deletion permanents here are positive. Their bipartite support of order n−1 is missing at most one edge in each row and column, so Hall's condition holds: a singleton has a neighbor, and two distinct rows together see every column.

### Comparing deletion positions in one corner

Put M=C(1,n). For i in the first K rows and j in the last K columns,

    M/2 ≤ C(i,j) ≤ 2M.                                     (2)

To change which row is deleted while keeping the column deletion fixed, expand the two permanents along the row present in just one of them. The cofactors in those two expansions are identical. Corresponding entries differ by at most 3K because the unperturbed rows differ by at most K and each of their two perturbations has magnitude at most K. Equation (1) applied to the original single-deletion matrix bounds the absolute change by 768K/n times that matrix's permanent. The same reasoning applies to a changed column deletion, and applies in the reverse direction. Two moves from (1,n) cost a multiplicative factor at most (1+768K/n)²<2 in either direction. This proves (2).

For a sharper estimate between two deleted columns j and j+ℓ, write π(r)=n−f(n−r) for 1≤r≤K, δ_r=r−π(r), and S=Σ|δ_r|. Every distance occurs at most twice in a column. Thus the sum of the absolute differences between the two columns of A(t) is at most nℓ+4S. The unperturbed difference at each row is at most ℓ and the total deviation from D in each column is at most 2S. In any common deleted row i in the upper corner, expansion along the differing columns and (1),(2) give

    |C(i,j)−C(i,j+ℓ)| ≤ (512M/n²)(nℓ+4S).                  (3)

### Summing the band derivatives

Let H_r=Σ_{i=1}^r C(i,n−r+i). When r>s, put ℓ=r−s. The additional ℓ terms in H_r contribute at least ℓM/2. Each of the s common row indices compares two deleted columns at distance ℓ. Hence (3) gives

    (H_r−H_s)/M ≥ ℓ/4 − E,       E=2048 K S/n²,              (4)

because 512K/n≤1/16. Set Y_r=H_r/M−r/4 and U_r=max_{v≤r}Y_v. By (4), 0≤U_r−Y_r≤E. Since U is nondecreasing and π is a permutation, the rearrangement inequality gives Σ (r−π(r))U_r≥0. Also

    W=Σ rδ_r=(1/2)Σδ_r²>0,       S²≤2KW.

Therefore Σ δ_r H_r/M ≥ W/4−ES ≥ (1/4−4096(K/n)²)W>0. Entrywise differentiation of the finite permanent polynomial and transpose symmetry give (d/dt)per(A(t))=2Σ δ_r H_r. Integration from 0 to 1 proves the claim. This argument uses no approximation of a permanent and no numerical assumption.

The date of the original minimum conjecture, July 5, 2024, and the preceding verified results are recorded in the [OEIS entry](https://oeis.org/A085807) and the [problem brief](https://lefttosolve.com/p/oeis-a085807/agent.txt).
