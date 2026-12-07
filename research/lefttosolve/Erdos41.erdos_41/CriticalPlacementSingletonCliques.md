# Linear singleton-colour obstructions for admissible critical placements

Assume a single ordinary integer B₃ set A supplies at least cH^(1/3) sites in an interval of diameter H for every sufficiently large H. Fix an integer R≥216 and H_j=R^j. There is a single bounded integer dilation λA and one infinite family of mutually disjoint blocks from it, each translated into [0,H_j] with at least κ H_j^(1/3) sites for all sufficiently large j, with the following property. For arbitrarily large J the raw placement 10H_i+D_i has an index clique of size at least c_R J in its singleton collision constraints already among the first J blocks. Thus any tag encoding protecting these raw pair sums uses at least c_R J different scalar tags up to those horizons. The premise is conditional; no positive all-prefix cubic B₃ example is supplied.

Here each D_i is a translate of the whole retained set into [0,H_i]. Its minimum need not be zero. Equivalently one can subtract its leftmost retained site and allow a raw marker in [10H_i,11H_i] instead of exactly 10H_i. This is a worst case across admissible placements. The construction does not establish the same obstruction with both the marker fixed at 10H_i and the data always normalized by their own minimum. It also leaves open whether suitable placement choices always admit bounded colours.

## An annular pattern at a genuine site of every large block

Let P be any set of N≥2 distinct integers within an interval of diameter W. Split it at the midpoint of its actual diameter interval and repeat on every nonsingleton descendant. Both children are nonempty and their actual diameters are at most half their parent's. Some root-to-leaf path has length at least log₂N. At its leaf z, for every ancestor of positive diameter D choose one of its extreme sites y with D/2≤|y−z|≤D. The far site lies in P; no coordinates are synthesized.

For any such positive distance Δ set i=ceil(log_R(6Δ)), or equivalently the first integer i with R^i≥6Δ. Then 6≤R^i/Δ<6R. Some positive integer λ≤64R satisfies

    (10+1/3) H_i ≤ λ Δ ≤ (10+2/3) H_i,

since the interval for λ has length at least two and upper endpoint <64R. At most 1+ceil(log₂(2R)) of the ancestor diameters give any one i: they lie in an interval of multiplicative width 2R and decrease by at least a factor two along the path. Keep one witness for each i, and then use pigeonhole to get one λ and one sign of y−z over at least

    log₂N / [128R(1+ceil(log₂(2R)))]

indices, with harmless integer roundings. The y's from distinct indices in this final class are distinct because the displayed target intervals are disjoint.

## Disjoint positive-density blocks and simultaneous placements

Put C=1000R². At each sufficiently large j use the premise at floor(H_j/C) to obtain Ω_{c,R}(H_j^(1/3)) old sites in a window of that diameter. Retain exactly floor(κ H_j^(1/3)) in P_j, avoiding all earlier choices, where κ is a sufficiently small fixed positive constant. The earlier pool has at most κH_j^(1/3)/(R^(1/3)−1) points, so the greedy disjoint choices are possible without changing κ over the sequence. All these P_j belong to the same original row.

Apply the annular lemma to P_J. Its retained witnesses have i≤J−1 because R^i<6RΔ≤6R H_J/C. After discarding the boundedly many indices before the first chosen block, at least η_R J indices survive for all large J, with a fixed η_R>0. Among the growing J choose one integer λ that recurs infinitely often (the sign can also be fixed). Take a subsequence J_t so widely spaced that deleting all indices ≤J_(t−1) loses less than half the lower bound. Each resulting set I_t of at least η_R J_t/2 lower indices lies strictly between J_(t−1) and J_t. No origin or upper witness block is requested twice.

For every i∈I_t choose any a_i∈P_i and denote the corresponding upper witness by y_i and its common upper leaf by z. Set

    d_i=λ|y_i−z|−10H_i,
    D_i={d_i+λ(a−a_i):a∈P_i}.

The point d_i is in [H_i/3,2H_i/3], while λ diam(P_i)≤64R H_i/C<H_i/10. The local block D_i consists of genuine integer translates of λP_i lying in [0,H_i]. Use its leftmost normalization λ(P_j−min P_j) on all other blocks, including all J_t. Whatever origins were chosen, equality of local sums with equal index multisets recovers equality on λA by adding the origins back. The disjoint original sets and genuine B₃ then identify the multiset of local sites with its block indices. This is precisely the compatibility proved in MovingWindowDigitCompression.md and used by the Sidon-tag reduction at 4fcaa9eb053e4524fb5e9e55add38c332e816a87.

The distinguished lower raw site x_i=10H_i+d_i equals λ|y_i−z|. The corresponding upper raw site Y_i=10H_J+λ(y_i−min P_J) has the form B+x_i on a positive-sign witness class or B−x_i on a negative-sign class, with the same B for all i∈I_t. In the first case x_i+Y_j=x_j+Y_i; in the second x_i+Y_i=x_j+Y_j. For all distinct i,j these are genuinely different raw pair multisets, since data from lower and upper blocks occupy disjoint geometric ranges. Padding with the same third term yields a triple collision. The multisets of block indices differ just by replacing i with j after the common upper J and the padding index cancel. Every pair i,j thus requires different colours in the actual residual constraint system.

For finite common parents supplying critical windows up to arbitrarily large horizons the same construction up to J gives arbitrarily large finite linear obstructions, with κ,η_R uniform. The single infinite family above uses the stronger single-source premise. In either formulation a universal bound on arbitrary permitted placements cannot establish the all-horizon counterexample.