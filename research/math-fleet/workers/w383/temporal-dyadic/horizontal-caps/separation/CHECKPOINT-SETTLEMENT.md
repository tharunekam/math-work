# A proportional exclusion range for pairs of large caps

For cap heights h at age a and k≥2 at age b=a+h+e, the preceding argument finds a black run of length k−e−1 starting at a moving offset q<2e whenever k≥e+2. The direct first-return constant is k≤4 for e=1 and h≥2. The clock proof gives an unbounded logarithmic separation at all scales.

A phase-specific transient count improves the finite proportional result. Every prefix of width m≤1,000,000 of every left-anchored input has reached one of its recurrent temporal cycles by age 21m/10, and every phase of those cycles has no black run longer than 27. These two finite premises imply
$$
 2e+27\le10^6,\qquad 10(h+e-1)\ge21(2e+27)\quad\Longrightarrow\quad k\le e+28.
$$
Only m=2e+27 columns matter. If k≥e+29, the required black interval includes at least 28 bits within this prefix, a contradiction. For h≥58, one convenient all-age consequence is
$$
 e\ge\min\{k-28,\ \lfloor(10h-577)/32\rfloor+1,\ 499987\}.
$$
In particular two caps of height at least 1,000,000 at the same fixed site must have an excess separation of at least 312,482 ticks, in addition to the entire first cap height. For much larger h and k the independent all-scale theorem supplies a diverging excess. These universal bounds concern cap events. They do not determine the cap mean at the singleton center.

## Settlement recurrence

In every candidate cycle a temporal column is a binary word, with common period p for the columns constructed so far. For absolute alignment phi store S(phi), an age after which actual histories with that alignment agree with the indicated prefix. Start at the permanent leading black bit with S=0. If the preceding column B has a 1 in its period, let u be the first time at least S(phi) with B((u+phi) mod p)=1. The new bit resets regardless of its former value at u+1. Hence S'(phi)=u+1 is valid for the longer prefix. If B vanishes identically, the update toggles the bit according to the known word A. When the p-step return is identity, each starting value selects one of the two periodic continuations. When it is a flip, the two values select phases separated by p in the doubled orbit. In both cases the previous S already suffices. This proves the recursion without assuming a uniform initial phase or a finite right tail.

The computation considers every such branch and phase at every width through one million, retaining the maximum positive part of 10S−21m at all widths. This quantity stays zero. At exactly one million columns the largest upper bound is 2,009,708. The script checks each new word against the local rule, and a second whole-state method enumerates all odd finite prefixes for widths 2 through 19. It computes each state's true transient and its absolute cycle alignment, and independently verifies the phase-specific bound. The million-column census is an executable finite certificate. The separation source and its unconditional clock counterpart are separately awaiting kernel replay.

If two consecutive black center ages are a and b, and h≥1 is the full cap at a, there are exactly e−1 visits to the spatial word 101 with two successive white center bits between them. Indeed nearest-black distance starts at h, decreases by one to 1, and stays there until the black at b. On a pair of consecutive white bits distance 1 forces both neighbors black. Thus when the next cap k is also large, the lower bound on e directly forces intervening checkerboard triples.

Run `node check-settlement.mjs`. The earlier all-seed orbit counts are credited in [CAP-SEPARATION.md](CAP-SEPARATION.md).
