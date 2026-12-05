# Each jump magnitude determines its missing position uniquely

For `w≥1`, put `Q=10ʷ−1` and let `s=sf(Q)` be the product of the primes with odd valuation in `Q`. Removing *both* three and seven leaves the full period:

```
ord_{s/gcd(s,21)}(10) = w.
```

The convention is `ord₁(10)=1`. In particular, for every scalar `a=1,…,10` the `w` residues `a·10ʲ mod s`, `0≤j<w`, are pairwise distinct. Ten is the largest initial scalar cutoff valid for every width: at `w=2`, `s=11`, and multiplication by eleven identifies the two residues.

## Removing the primes without losing the order

At odd width, seven does not divide `Q` because ten has order six modulo seven. Removing three cannot affect the order, since ten has order one there. Apply the squarefree full-order theorem. [Full-order theorem](FULL_ORDER.md)

For a doubling `w=2t`, put `M=10ᵗ`. The positive odd factors `M−1,M+1` are coprime. All the primes of odd valuation in `M−1` retain that valuation in `Q`. In addition, `M+1≡2 mod 3` has a prime `p≡2 mod 3` of odd valuation: otherwise its prime factorization would have character +1 modulo three. This prime is neither three nor seven. It satisfies `ordₚ(M)=2`, so `v₂(ordₚ(10))=v₂(t)+1`. If the old retained primes give order `t`, their least common multiple with the new order supplies `2t`; it cannot exceed `2t`, since all retained primes divide `10^{2t}−1`. Induction on the power of two in the width proves the identity.

The same proof allows deleting an entire fixed class of primes: remove three and every prime `p≡1 mod 3` for which ten has even order. None of these even-order primes divides a repunit at odd width, and every doubling supplies a new 2-part witness congruent to two modulo three. The seven-deletion identity is the instance needed for decimal digit magnitudes.

Now `a·10ʲ≡a·10ᵏ mod s` implies `10ʲ≡10ᵏ mod s/gcd(s,a)`. For `1≤a≤10` the only possible common primes are three and seven, so this modulus still supplies order `w`. Hence `j≡k mod w`.

## Cyclic decimal consequences

Let a primitive nonconstant word satisfy the square reduced-denominator conditions for both its value and its cyclic absolute-difference value. Each signed jump sum is divisible by `s`. If all jumps of one sign except one are known, along with the last jump's magnitude `a`, its position must solve `a·10ʲ≡−K mod s` where `K` is the already known sum. **At most one position solves that congruence, for every magnitude including seven.** [Signed-jump divisibility](RESULT.md)

If the sign consists of equal jumps of magnitude `a` at distinct positions `b,b+j,…,b+(k−1)j`, multiplying the weighted sum by `10ʲ−1` gives `s|a(10^{kj}−1)`. The new order identity yields `w|kj`. Consequently the containing coset has size `m=w/gcd(w,j)` dividing `k`. Since the positions are distinct, `k≤m` and **the progression fills its coset**. Grid transfer now gives `sf(10^{w/k}−1)|rad(ak²)=rad(ak)`, so `w≤ak²` and `k≥178` by the universal small-grid exclusion. This removes the former magnitude-seven exception. [Grid transfer](GRID.md) · [Complete grid-order exclusion through 177](../grid-through-177/RESULT.md)

There is also a uniform count at every fixed number of changes. If there are exactly `k≥4` nonzero signed changes, the number of qualifying primitive **cyclic** words is at most

```
10 (k−3) 9ᵏ w^{k−3}.
```

The pointed count is at most this quantity times `w`. Both signs occur at least twice. There are `k−3` choices for the number of rises and at most `9ᵏ` labeled magnitude choices. Fix one distinguished rise at position zero. Leave one other rise and one fall undetermined; assign positions to the remaining `k−3` labeled events in at most `w^{k−3}` ways. The two sign congruences recover each reserved position in at most one way. The signed sequence determines the word up to an additive constant with at most ten possible values. Every cyclic word admits at least one such labeling and rotation, which suffices for an upper bound. The sharper coefficient at `k=4` is 108. [Four-change count](../two-jump-characters/FOUR_CHANGES.md)

The replay checks the reduced period and all 708,760 scalar–phase entries over the 376 completely factored initial widths. From this directory run `python3 -I phase_replay.py ../../../h2-screen/lucas100.json ../periods101-200/certificates.json ../periods201-376/factors.json`.
