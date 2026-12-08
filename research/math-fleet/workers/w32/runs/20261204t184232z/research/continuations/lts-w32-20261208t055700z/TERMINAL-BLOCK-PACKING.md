# Terminal-block residue packing for masks with singleton conditional fibers (research only)

This goes beyond the local orientation-shadow obstruction. It permits arbitrary correlations across all earlier blocks, including one A orientation per full support and singleton conditional fibers in both colors. It shows that *excessively* separated last blocks can suppress actual collisions.

## A. Exact global switch obstruction

Fix one A support S and p outside S (any block), and the Gaussian prime beta over p prescribed by the B word's cancellation equation. For two distinct orientation words on S, let U be their switched primes and F the product of the oriented denominator factors in U before switching. D'/D=conj(F)/F modulo beta. All factors are units there. Therefore
 D'=D mod beta iff p divides Im(F).
Since each factor has odd real/even imaginary parts, Im(F) is even. It is also nonzero: F=conj(F) would, by Gaussian unique factorization, force each prime chosen in F to occur with its conjugate, contrary to nonempty U containing each distinct rational prime only once. Thus equality of residues forces
  N(F)=product_{r in U} r >= 4 p^2.
In particular any set of orientation words of switch-product diameter <4p^2 has at most one erasing word for this p. The erasing subset of an arbitrary correlated mask has weighted Hamming minimum distance >=2 log(2p) with weights log(r). The one/two comparable-block switch theorem is a special case. The previous exact p=101 three-switch example demonstrates why the bound cannot be replaced by unweighted Hamming injectivity at distance three.

For p in a terminal block [X,2X], if the product of ALL possible earlier switched primes is <2X and at most one terminal prime switches between any two words, then the switch-product bound holds. This does not require any same-block conditional fiber. It also works if the terminal orientation is fixed. No claim that all cross-block products remain injective without this numerical hypothesis.

## B. Terminal-block support decoder and arbitrary early masks

Use A={u q/D}, B={i q/E}, with q squarefree product of the allocated split primes and positive odd u coprime to q. Let the terminal block P_* be in [X,2X], with each support choosing t>0 terminal primes. Assume:

1. For A, the terminal oriented factor product G_U depends ONLY on its terminal support U. The earlier factor product F is arbitrary, with |F|<=R for every A word, and 4 R^2<X.
2. At a shared terminal prime the two colors' orientations are opposite. (Sufficient: use fixed opposite references throughout the terminal block.)
3. Distinct B terminal supports have half Hamming distance at least d>0. For each B terminal support there are at most M distinct full B supports; orientation masks on those supports can be arbitrary.

Let m=|A|, n=|B|, and let g_A be the number of occupied A terminal supports. Define C_* as the number of actual outside erasures in the terminal block, counting eligible (a,b,p) with p in B terminal support but not A terminal support and p^2|N(a-b).

For fixed b,p and an eligible A terminal support U, write D=G_U F. The exact outside erasure condition is D congruent to -i u E modulo beta (beta conjugate of the B denominator factor at p). G_U is a unit modulo beta. Thus F belongs to a single Gaussian residue coset. Distinct F,F' in that coset differ by a nonzero multiple of beta and hence |F-F'|^2>=p. But |F-F'|<=2R<sqrt(X)<=sqrt(p). This is impossible. Each F identifies the entire A word at fixed U (Gaussian UFD, or directly D=G_U F), so at most one A point per eligible U erases this p. Therefore C_*<=n t g_A. If each terminal fiber has size at least s, then more precisely C_*<=(mnt-O_*)/s, where O_* counts all shared terminal omissions. No constraint on earlier A supports or orientations is used.

At a nonzero pin a, use only terminal residues:
 R_a(L) = {p in U:p does not divide L} union {p in P_* outside U:p^2 does not divide L}.
As all shared terminal orientations are opposite, R_a(L) is the B terminal support minus its actual outside erasures. Its missing cardinality e=t-|R_a(L)| is determined by L. When e<d the terminal B support is determined by the label. This fixes at most M full supports; each is one origin circle, and a circle centered at the nonzero pin meets any such origin circle in at most two points. Hence every low-erasure label has at most 2M points at this pin, also among all B points because e is determined by L. Let Bad be the number of actual edges with e>=d. Summing pinned counts gives
  2 M K >= n - Bad/m >= n - C_*/(md)
          >= n [1 - t g_A/(m d)].
This is a bound on the actual complete cross-distance palette. It remains valid with zero right side truncated at zero. For balanced masks with m=n, terminal support code consisting of h disjoint groups (d=t), exactly s=n/h points per group in each color, and M=1:
  O_*=n^2 t/h, C_* <= n t (h-1),
  K >= (n-h+1)/2.
This is uniform in admissible u. One may derive the same bound directly from Bad: when all d=t terminal omissions of an outside B group are erased, each eligible A group has at most one such A point.

The numerical hypothesis is on the **earlier denominator height**, not the whole physical point-set height. Large squarefree CRT modulus alone is not enough. Nor is the decoder valid if many full B supports share the same terminal support without including M. When M grows the bound can be weak.

## C. Genuine balanced construction with singleton conditional fibers

Choose k>=3, h>=3, L>=2. For earlier j<k, choose arbitrarily separated comparable blocks P_j of h t_j primes with t_j>=L. Index each cyclically 0,...,h t_j-1. For g=0,...,h-1 and ell=0,...,L-1, the A support in earlier block j is the t_j consecutive slots starting at g t_j+ell modulo h t_j, all with fixed reference orientations. Thus both g and ell can be recovered from a single earlier block's support. The B support is always the base group of t_j slots starting at g t_j, with one flipped orientation at slot ell, relative to the opposite A reference. Synchronize the SAME ell across all earlier blocks. For terminal block P_k use the h disjoint base groups of t_k primes in both colors, with fixed opposite orientations and no ell dependence. Choose its lower endpoint X_k>4 product_{j<k}(2X_j)^t_j. Arbitrarily large fixed-modulus split-prime blocks exist by PNT; trim fewer than h primes.

Both colors have n=hL distinct points, disjoint by odd-real/even-imag parity versus the i rotation. A has a single orientation at each full support and all support block-conditional fibers singleton (fix all but any one block; at least one earlier block remains and determines g,ell). B has one full support per terminal group, L synchronized orientation choices, and every conditional orientation fiber is singleton. This escapes both the local shadow and the flip-involution hypotheses. For A, R^2<=product_{j<k}(2X_j)^t_j; all hypotheses of B hold with M=1, s=L. Hence K >= (n-h+1)/2, approaching n/2 as L grows, irrespective of separation or scale u.

For every allocated p there is an A word containing it (ell=0 suffices) and a B word containing it with opposite orientation (choose any ell not flipping that slot, possible for L>=2). Thus p does not divide the spectrum gcd. For every mixed pair at most t_j primes of block j fail p divisibility, so PNT as in the preceding construction gives a fixed positive covered sum log(p)/p per block when h>=3, after trimming and taking blocks large enough. Raw coordinate height/q <= max(1,u)/sqrt(product_j X_j^t_j); normalize by square root of actual common spectrum gcd for primitive squared labels without losing covered allocated primes. The family has growing weighted prime mass, very sparse physical masks and genuinely correlated varying supports/orientations, yet cannot achieve the root asymptotic.

## D. Research directions and checks

The theorem suggests that a productive construction must avoid a dominant terminal modulus that sees all earlier denominator choices injectively, or give B many different full supports projecting to each terminal support, or vary terminal factors enough to defeat the coset packing. The former is consistent with the exact global switch-product criterion. None of these conditions alone suffices to obtain a small actual palette. Test both the extreme terminal separation construction and deliberately smaller terminal blocks for actual repeated erasing pins; do not conflate erasure collision with equality of distances. No root proof or official checker acceptance.
