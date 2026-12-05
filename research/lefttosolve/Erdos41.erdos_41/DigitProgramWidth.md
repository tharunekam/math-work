# Every finite Sidon row has large digit-recognition complexity

Let S⊆[0,bᴸ) be a Sidon set of k integers, allowing repeated summands in its defining uniqueness condition. Suppose a deterministic program recognizes S exactly by reading the L base-b digits once each, in any prescribed order. It may use different transition tables at each position. Let wⱼ be the number of states at layer j that can be reached by at least one digit prefix. Then

    k ≤ w_L + b Σ_{0≤j<L} wⱼ.

In particular a width-w program has k≤w(1+bL). For a B₃ row of k nonnegative integers with last term ≤Dk³, exact binary membership needs width at least k/(1+2⌈log₂(1+Dk³)⌉). This is a direct finite restriction on every row. To pass from a nonempty B₃ row to Sidon, append the same fixed row element to both pairs in any pair-sum equality and cancel it from the equal multisets.

## Counting the accepting words

At a state v in a fixed layer j, take P(v) to be all j-digit prefixes reaching v and T(v) all suffixes that lead from v to acceptance. Since the machine is deterministic and the read order is fixed, every concatenation of an element of P(v) with an element of T(v) is accepted. If P(v) and T(v) each have two distinct elements, these four words represent four distinct integers. Their opposite corners have equal sums. Each digit position belongs wholly to the prefix or wholly to the suffix, so its contribution on the two sides agrees. This contradicts Sidon.

Consider an accepted word. If every state on its path is reached by exactly one prefix, then its final state determines the word. Otherwise let j+1 be the first layer on its path whose state has at least two reaching prefixes. The state at layer j determines the entire prefix up to that layer. The next digit determines the edge and therefore the new state. By the preceding paragraph this new state has a unique accepting suffix. The entire accepted word is determined by that edge, including its layer. This injectively assigns each accepted word to a terminal state or to one of at most b wⱼ edges at layer j. It proves the inequality.

For ordinary finite automata with canonical input words (no leading zeros), the same logarithmic bound on the cumulative number below bᴸ follows by feeding fixed-length strings with leading zeros to a machine that ignores them until its first nonzero digit. This needs at most one extra state and may handle zero separately.

## Classification for a fixed automaton

An infinite Sidon set recognized by a fixed finite automaton in base b differs finitely from a finite union of geometric rays {c₀+c₁ b^(mk):k≥0}, with rational constants and m>0. A finite automaton in the usual most-significant-first order suffices for this conclusion, and a regular language read from the other end can first be reversed and determinized.

Indeed the counting estimate gives O(L) accepted canonical words of length at most L. Restrict to states that lie on some accepting path. Every cyclic strongly connected component of the trimmed automaton is a single directed cycle. Otherwise there are two different internal outgoing digits at some state. Follow each by a path back, giving two loop words with different first digits. Repeating each to reach a common length and concatenating arbitrarily many of the resulting loops produces exponentially many accepted words below a linear length bound.

An accepting path cannot visit two different cyclic components. Pump the first and second cycles independently up to L times to obtain Ω(L²) words of length O(L). These words are distinct: determinism fixes the graph path for a given word, and the time spent in each separate component identifies its number of cycles. Therefore all accepting canonical words form a finite union of singletons and languages u vᵏ w, with fixed v nonempty. Evaluating these strings as integers and summing a geometric progression gives exactly the displayed ray shapes. The counting argument is elementary and also allows arbitrary time-dependent programs in its finite version. The [field-recurrence proof](BoseLineCompactness.md) has different hypotheses and its [common-center refinement](BoseFrobeniusCenter.md) uses affine field geometry.

## Exact width for the two current extremal examples

The [replay program](digit_program_width.js) computes the smallest possible maximum layer width over all bit orders, for complete deterministic layers including the rejecting residual. At a subset M of bits already read, two prefixes can merge exactly when their sets of acceptable assignments to the remaining bits agree. Enumerate these residual sets, including the empty one when appropriate, to find w(M). Then

    P(M)=max(w(M), min_{i∈M}P(M−{i})),
    T(M)=w(M)+min_{i∈M}T(M−{i}).

P minimizes peak width, T total layer width. The two criteria may choose different orders. Twelve bits suffice for the optimal rank-15 row and the current rank-16 incumbent. Both require peak width exactly nine. The minimum total layer widths are 67 and 70, respectively. The [receipt](receipts/digit-program-width.json) gives the explicit bit orders, all their layer widths and source hash. An independent explicit truth-table calculation tried the 24 bit orders for each of the 1,919 Sidon subsets of [0,16), matching both dynamic programs throughout.
