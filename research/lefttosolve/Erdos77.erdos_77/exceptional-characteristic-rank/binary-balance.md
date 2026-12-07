# A nearly balanced induced subgraph in the binary case

Suppose k tends to infinity, G is a (k,k)-avoider on R(k,k)−1 vertices, and it admits an arbitrary-diagonal fitting matrix over a field of characteristic two of rank r ≤ Ck for a fixed C. Then G contains an induced subgraph H on at least 2^(k/5) vertices which satisfies the following condition. For every two disjoint subsets S,T of H, each of size at least 2^(−k/40)|H|, the fraction of red edges between S and T differs from 1/2 by less than 2^(−sqrt(r+1)−1). The same H contains every simple graph on floor(k/64) vertices as an induced subgraph, for all sufficiently large k.

This concerns the structure required of a low-rank binary critical fit. It does not assert the existence of such fits. The fixed-odd-characteristic obstruction uses bias present in every binary-valued prime-field matrix; binary rank has the balanced possibility treated here.

## Preparing the representation

At most r²+r diagonal entries are nonbinary, by the entrywise-square argument. Split the rest into zeros and ones, using the ordinary complement adjacency on the one-diagonal part. The larger part has order (R(k,k)−1−O(k²))/2 or more. Its ordinary Boolean adjacency has F₂-rank at most r+1 by the nonvanishing-minor criterion. Erdős's lower bound gives order at least 2^(k/2−o(k)). Pick one vertex per distinct entire adjacency row, losing a factor of at most k−1. Factor the entire ordinary matrix through F₂^(r+1). The retained row factor vectors are distinct, and symmetry gives the same for the column factor vectors. Keep these original factors on every subsequent restriction. No further compression is needed.

Write m=r+1. The binary approximate-duality lemma of Ben-Sasson, Lovett and Ron-Zewi states that if two sets of vectors in F₂^m have absolute average sign at least 2^(−sqrt(m)), each contains a subset of relative size at least 2^(−O(m/log(m+2))) on which the pairwise signs are constant across the two sets. Their polynomial Freiman–Ruzsa hypothesis is now a theorem of Gowers, Green, Manners and Tao. On disjoint vertex sets the absolute average sign is exactly twice the deviation of the red edge density from 1/2.

## Stop at an induced graph with small discrepancy

Start with the retained ordinary graph and put δ=2^(−k/40). If a node U fails the displayed balance property, choose violating disjoint subsets S,T each of size at least δ|U|. Apply the binary theorem to their original, distinct factors. This yields two disjoint children joined in one color, each of size at least |U|·2^(−k/40−O(m/log(m+2))). Complementing the original graph on the one-diagonal part preserves the absolute deviations and exchanges the two colors.

If every node through depth eleven failed, a full binary tree of twelve splits would have each leaf of size at least 2^[(1/2−12/40)k−o(k)]. This exceeds 2^(k/8). By the exact leaf-width bound in [the odd-characteristic argument](fixed-odd-characteristic.md), each leaf contains both a red and a blue clique of order ceil(k/64). Its 4,096 leaves have 64 joined in one color by the cograph product lemma. Their corresponding internal cliques would produce a forbidden monochromatic k-clique. Thus a node H at depth at most eleven satisfies the balance condition. It has size at least 2^[(1/2−11/40)k−o(k)] ≥ 2^(k/5). The o(k) bounds hold uniformly when r≤Ck, including bounded r.

## Embedding every graph on floor(k/64) vertices

The rank m in such examples tends to infinity. For instance, a reduced ordinary binary matrix of rank at most m has at most 2^m distinct rows, while the retained graph has exponentially many. Thus the balance property puts all eligible disjoint-pair densities strictly between 1/3 and 2/3 for large k.

Fix any desired graph on t=floor(k/64) labeled vertices. Start from t disjoint candidate pools in H, each of size at least |H|/(2t). Choose its vertices in the prescribed order. For a particular later pool P, fewer than ceil(δ|H|) candidates in the current pool can have fewer than |P|/3 neighbors of the prescribed color inside P. Otherwise those candidates and P would violate the pair-density bound. Exclude these exceptional candidates for each later pool, choose a remaining vertex, and restrict each later pool to its appropriate neighbors. Every surviving pool loses at most a factor of three per round and still has at least |H|/(2t·3^t) vertices.

The inequality 2t²·3^t δ→0 follows from 3^40 < 2^64. Also δ|H| grows exponentially. Therefore |H|/(2t·3^t) exceeds t ceil(δ|H|) for all sufficiently large k. This proves the greedy choice is always available and completes every required induced embedding. Universality for graphs of this order alone does not force a forbidden k-clique.

## References

E. Ben-Sasson, S. Lovett and N. Ron-Zewi, *An additive combinatorics approach relating rank to communication complexity*, J. ACM 61 (2014), Lemma 1.10 in the preprint. [Preprint](https://www.ias.edu/sites/default/files/math/csdm/11-12/slovett_an_additive_combinatorics_approach.pdf). W. T. Gowers, B. Green, F. Manners and T. Tao, *On a conjecture of Marton*. [arXiv:2311.05762](https://arxiv.org/abs/2311.05762).
