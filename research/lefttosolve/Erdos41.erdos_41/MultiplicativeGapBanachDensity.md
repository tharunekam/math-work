# Exact multiplicative upper Banach density of B_h site differences

For A⊂ℕ put D_A={a−b:a,b∈A, a>b}. Multiplicative upper Banach density is the supremum of limsup |D_A∩F_n|/|F_n| over finite multiplicative Følner sequences of positive integers, meaning |mF_n△F_n|=o(|F_n|) for each fixed positive integer m.

| Order of uniqueness of equal-length sums | Largest possible multiplicative upper Banach density of D_A |
|---|---:|
| B₂ | 1 |
| B₃ | 1/3 |
| B_h for h≥4 | 0 |

All extrema refer to actual infinite integer rows. At h=3 the extremizing row can satisfy A(x)≫x^(1/5) at every large cutoff and can be selected inside any prescribed host of lower asymptotic density greater than one half. Two arbitrary B₃ gap spectra together have multiplicative upper Banach density at most 2/3; one row and its double already attain this bound. These are multiplicative statements about the full gap sets, independent of a cutoff on their witnessing sites.

## Uniform arithmetic removal for the B₃ gap labels

For every t>0 and M≥1 consider H={j∈[1,M]:tj∈D_A}. Its |H| positive differences have unique endpoint pairs. Draw the corresponding |H|-edge simple graph on those sites of A. A Schur solution u+v=w in H forces its three edges to make one triangle: B₃ balances all heads and tails and a directed circulation of three nonloop edges must be a triangle. A triangle accounts for at most two ordered solutions. The number of triangles in an m-edge graph is at most (2m)^(3/2)/6. Indeed the adjacency matrix has square eigenvalue sum 2m, and six times the triangle count is its third trace. Thus H has O(M^(3/2)) ordered Schur solutions uniformly in t and A.

It follows that one can delete o(M) elements from H to leave a sum-free set, with the same uniformity. Embed [1,M] in ℤ/(3M+1)ℤ, where the equation u+v=w for these entries has no wraparound. Apply the arithmetic triangle removal lemma to H,H,−H and take the union of the three deletion sets after undoing signs. [Green's arithmetic removal theorem, also stated as Theorem 1 in Král’, Serra and Vena](https://iti.mff.cuni.cz/series/2008/385.pdf)

## Transferring an arbitrary finite additive test to every multiplicative Følner sequence

For fixed k≥1 and finite nonempty F⊂ℕ let μ_k(F) be the largest fraction of F coverable by k sum-free subsets. Put c_k=inf_F μ_k(F). Uniformly over k B₃ rows A_i and any multiplicative Følner sequence, the upper density of their union of gap sets is at most c_k.

In fact fix F and T=max F. For each t>0 and i, delete o(M) integers from {j≤TM:tj∈D_(A_i)} to make it sum-free, by the preceding estimate with fixed T. Among a≤M, all but o(M) satisfy that aF misses every deleted site in every row: each deleted integer has at most |F| choices of a satisfying af equal to it. For each remaining a, the f∈F such that taf∈⋃D_(A_i) are covered by k sum-free colour classes. Hence, uniformly in t,

    (1/(M|F|)) Σ_(a≤M,f∈F) 1_(⋃D)(taf) ≤ μ_k(F)+o_(F,k)(1).

Average over t in a multiplicative Følner set F_n. For fixed a,f the mean differs from the mean of 1_(⋃D)(t) by at most |af F_n△F_n|/|F_n|. Let n tend to infinity, then M tend to infinity, then take the infimum over F. This proves the upper bound without exchanging two varying-size limits.

For k=1 the Eberhard–Green–Manners theorem gives c₁≤1/3; Erdős's random-circle-arc argument gives c₁≥1/3. In the latter argument retain all f with 1/3<{θf}<2/3 for uniform θ modulo one. These elements are sum-free and their expected proportion is 1/3. The later multiplicative Følner version of the finite sum-free theorem also suffices. [Eberhard, Green and Manners, Annals 180 (2014), Theorem 1.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v180-n2-p05-p.pdf) · [Eberhard, Følner sequences and sum-free sets](https://arxiv.org/abs/1401.6390)

## Attainment by whole integer gap spectra, with a polynomially dense row

Start with any fixed multiplicative Følner sequence F_n. For each n take a largest k-colourable sum-free union in F_n and partition it into sum-free classes S_(n,i). Construct one B₃ row for each colour. At stage n choose a common integer dilation L_n larger than ten times the greatest previously assigned site on any row. On row i introduce one ordered pair f_s, f_s+L_n s for each s∈S_(n,i). Select the f_s successively very far above all earlier sites at this stage and the maximum magnitude of all prescribed shifts, for instance each f_s greater than 100 times their sum. If a host of lower density δ>1/2 is prescribed, require both members of the pair to belong to that host. For any fixed shift its two required translates intersect with lower density ≥2δ−1.

The enlarged row is B₃. An equal comparison of three sites against three first forces the number of occurrences of each new tag f_s to agree, by inspecting the largest unmatched tag term; the total shift and earlier terms cannot absorb it. The old entries on the two sides then have equal counts. Their partial-sum difference is a multiple of L_n with magnitude at most three times the previous maximum, hence is zero. The remaining signed equation is on at most three internal steps from S_(n,i). Sum-freeness and uniqueness of the steps exclude every possibility except cancelling equal steps within a single tag. Old terms agree as multisets by the old B₃ property and common padding.

The union of the final spectra captures the chosen subset of L_n F_n. The dilated boxes form another multiplicative Følner sequence, and the captured fractions are at least c_k. Thus the supremum is attained. For k=1 this gives the promised 1/3. Since D_A∩2D_A is empty (a doubled positive gap cannot occur by B₃), its union with 2D_A has twice its density along an extremizing Følner sequence. Together with subadditivity this proves c₂=2/3.

For all-scale polynomial growth delay stage n until the number of ordinary greedy source choices on each row exceeds both n² and the square of the cumulative number of all tagged sites planned through that stage. Between stages append to the assigned set the least member of the host larger than the previous greedy source which remains distinct and B₃. This can lie below a previously assigned high tag. With m assigned sites there are O(m^5) forbidden new integers: a nontrivial collision has an unequal positive number of occurrences of the proposed x on the two sides (otherwise cancel and use the old B₃ property). After cancellation it determines x from at most five old sites and an integer coefficient from 1 to 3. The rejected set grows with the assigned row. Thus every host integer below the j-th chosen source has been selected or is still forbidden; the total assigned size then is O(j), giving x_j≪_δ j^5. All later tag insertions preserve the selected sources.

## Sidon and higher orders

For B₂, iterate over all positive integers d. When d is missing, add a pair f,f+d sufficiently far above the current finite set. Its positive differences to old sites are distinct unless an old gap equals d; all other comparisons are separated by taking f large. The resulting Sidon row represents every positive difference.

For B_h, h≥4, the following stronger uniform estimate applies. Write s=floor(h/2). The number m of full gap labels in any N-term real arithmetic progression of nonzero step is O_h(N^(1/s)); the position and common difference are arbitrary. Draw those m uniquely represented positive differences as edges. An ordered comparison of s labels summed against s other labels gives a balanced directed multigraph of 2s edges: B_(2s) makes its head and tail multisets equal. Its oriented edges decompose into directed closed walks of lengths at least two. For each prescribed ordered cycle decomposition, a walk of length ℓ in the underlying m-edge graph has at most (2m)^(ℓ/2) closed realizations, by the adjacency trace and its square eigenvalue sum. There are only O_s(1) choices of index order and cycle decomposition. Thus the s-sum energy is O_s(m^s). The s sums of progression labels take at most sN distinct values, giving energy at least m^(2s)/(sN) by Cauchy–Schwarz. Combining the bounds proves the estimate (the cases m=0 and N=1 are immediate).

For every t>0 this gives |{j≤N:tj∈D_A}|≪_h N^(1/s). Average over t in any multiplicative Følner sequence and use invariance under each j≤N, then let N tend to infinity. This proves multiplicative upper Banach density zero for h≥4.

The exponent 1/s for a progression is sharp uniformly over finite rows even when h=2s+1. Choose a finite ordinary B_s set of size ≫_s W^(1/s) in [1,W] for arbitrarily large W, for example the s power-sum digits over a prime field in carry-free base sp (p>s), with Newton's identities giving uniqueness. Translate it into [T,T+W] for T>(2s+1)W. Its fixed-size sums up to order s are unique, and comparisons of unequal numbers of positive steps with total length ≤h cannot balance because of the narrow interval. Realize every step as one tagged two-site gap in a finite ordinary B_h row by making its tags independent in radix greater than 2h, with an offset unit larger than every allowed signed step sum. In a balanced tag comparison, steps of opposite signs number at most s on each side whenever their counts agree. The B_s condition recovers the two multisets. This constructs the required W-term progression up to an immaterial endpoint (length W+1).

These exact extremal gap results control multiplicative rather than additive scales. They do not resolve the unrestricted Erdős 41 cubic-normalized site-counting liminf.
