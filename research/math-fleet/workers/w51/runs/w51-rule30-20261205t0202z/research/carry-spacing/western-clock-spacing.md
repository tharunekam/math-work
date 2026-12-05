# Spacing of left-edge clock doublings and the dyadic carry

Write D_j(t) for the actual singleton bit at site −t+j, and Q_j for the least eventual common period of D_0,…,D_j. The calculations below use zero-based indexing. An eventually zero column means a moving diagonal that is all white after some finite age.

**Claim.** After a doubling that raises the prefix clock to at least eight, the next doubling occurs at least 41 positions later, if it occurs. For every k≥9 and every 0≤j≤41(k−9), the entire left prefix through j at age 2ᵏ already has its eventual phase zero. In particular, for all such indices,

    D_j(2ᵏ) = D_j(2^(9+ceil(j/41))).

This is an unconditional statement about genuine singleton rows. The finite part of the argument is reproducible Python enumeration. It has no Lean checker receipt.

## Clock reset and exact transducer

The moving-left recurrence is

    D_{j+2}(t+1) = D_j(t) XOR (D_{j+1}(t) OR D_{j+2}(t)).

The leftmost cell stays black and D_1 is eventually black. Let Q be the eventual common period through i. Once that prefix is periodic, a black at D_i resets D_{i+1} independently of its own previous bit. If such a black occurs in the repeating block, D_{i+1} shares its period Q after at most Q further ticks. If D_i is forever white, D_{i+1} toggles by D_{i-1}(t). Odd parity over Q ticks flips D_{i+1} under a shift by Q; even parity preserves it. In the former case Q_{i+1}=2Q and the least period of D_{i+1} itself is 2Q, since Q is a power of two. This is the classical period-doubling criterion. [Rowland, *Local Nested Structure in Rule 30*, section 5](https://wpmedia.wolfram.com/sites/13/2018/02/16-3-4.pdf) · [Sponsor's left-clock recurrence](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4ccbd62691332643e485fcc55dbe79f15dde3252/lean/Ruliology/CellularAutomata/Rule30FiniteDiagonals.lean)

Fix such a doubling, so D_i=0 eventually and D_{i+1}(t+Q)=1−D_{i+1}(t) eventually. Suppose also that D_{i+d} is eventually all white. Work after both white tails and the periodic prefix through i+d have begun. The changing interior at a tick is a (d−1)-bit word u, with D_{i+1} the low bit. The full set of permitted successors is as follows. Compute

    v = (u << 2) XOR (u OR (u << 1)).

If bit d−1 of v is 1, there is no successor, because the right boundary would be black at the next tick. Otherwise truncate v to d−1 bits; both values of its low bit are permitted. For the physical trajectory that bit is fixed by the exterior D_{i−1}, which we allow to vary freely to obtain a superset. The other bits and the tested boundary follow the displayed recurrence exactly.

The two states at times t and t+Q belong to the same strongly connected component of this one-row graph, since both occur on a single periodic physical trajectory. Their low bits differ. Restrict the product of that component with itself to pairs with different low bits and require each coordinate to make a permitted move. The physical pair traces a cycle in the resulting graph. Its least period must be a power of two and a multiple of 2Q, since it displays D_{i+1} in its first coordinate. The full physical prefix through i+d has an eventual power-of-two period, which also bounds the pair period by divisibility.

The exhaustive results for 2≤d≤40 are below. Only components containing a directed cycle are listed; every listed component is a single directed cycle, with no extra internal outgoing edge.

| Distance d | Cycle lengths of paired components |
| --- | --- |
| 5 | 2 |
| 21 | 4 |
| 23 | 10 |
| 26 | 4, 4 |
| Other distances from 2 through 40 | none |

At d=1 the candidate white column is the complementing first interior bit itself. For 2Q≥8 none of the short listed cycles can carry the physical pair, and a 10-cycle cannot divide any power of two. Thus the next eventual white column, and in particular the site of the next doubling, is at distance at least 41. The measured singleton positions of the early doubling events were known before this calculation. [OEIS A364239](https://oeis.org/A364239)

## Exhaustive construction and odd-distance argument

The literal checker includes every word before restricting to recurrent trajectories. The second checker generates just the words that already have the required white right boundary for the next h=floor((d−1)/2) ticks, before another external input could reach it. For each s=1,…,h the value at the right boundary s ticks later is the bit at initial position d−2s XOR a function of higher positions up to d. This follows by induction, since the leftmost input in the recurrence enters with XOR coefficient one. Starting from the right side, pick position d−2s+1 freely, then solve uniquely for position d−2s. For even d, position 1 is also free at the end. Exactly 2^floor(d/2) feasible words remain. Every periodic path survives this reduction. The resulting graph is small enough to enumerate width 40 directly.

An analytic bound holds at every odd distance d=2m+1, including distances beyond the table. With the current interior word fixed, the two decisions for the next low bit first differ at position 1 at the next tick. After m more ticks their difference reaches the right boundary at 2m+1 with XOR coefficient one. Later inputs cannot reach that position by that time. The current word therefore determines at most one next choice compatible with a forever-white boundary. The deterministic periodic trajectory uses at most 2ᵐ distinct feasible words, implying 2Q≤2ᵐ. Equivalently, d≥2 log₂(2Q)+1. This argument alone covers every odd spacing, but leaves open large even spacings.

## From spacing to an explicit time bound

The first three doublings may be counted freely. Every later doubling must be at least 41 positions after the preceding one, so Q_j≤8·2^floor(j/41) for every j. In the reset argument any existing start time for prefix period Q_j gives a start time at most Q_j ticks later for the next prefix. Starting with D_0 from time zero therefore gives an onset T_j≤sum_{s<j}Q_s. At j≤41(k−9) this is bounded by 8·41·(2^(k−9)−1)<2ᵏ. Furthermore Q_j≤8·2^(k−9) is a power of two dividing 2ᵏ. Taking the first eligible dyadic exponent for j proves the claimed phase calibration.

For 1≤j<2ᵏ let S(k,j) be the XOR of the nonzero submask terms in the same-age Lucas identity at offset r=2ᵏ−j. Under eventual center period P=2ᵛ, let w be its repeating residue word. For all sufficiently large k, throughout 1≤j≤41(k−9),

    S(k,j) = w(−j mod P) XOR D_j(2^(9+ceil(j/41))).

Thus two consecutive large dyadic rows have identical carry parities on this whole growing overlap. The rightmost term is a precomputable western value, independent of the center samples under test. The guaranteed strip is still logarithmic in the physical age and does not reach the western pivot of a one-coefficient offset r=2^h, whose distance from the left edge is at least 2^(k−1). No contradiction for a hypothetical alternating center follows here. [Same-age carry identity](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4ccbd62691332643e485fcc55dbe79f15dde3252/lean/Ruliology/CellularAutomata/Rule30SameAgeLucasCarry.lean)

Run `python check_shrunk_graph.py 40` for the full table. The independent state-space enumeration `python check_white_spacing.py 20` checks all shorter widths from all initial words. Both use the standard Python library.
