# Heights 10 through 15

At height h, a full rank-h ray beginning at N, of dyadic step Q and dimension s=log₂(B/Q), is impossible whenever 2A−N>Γ_h(s)B. The following values bound every s≥3h+1. The proof uses the archived sparse cone at s≥ceil(64h/7) and finite downward induction in the remaining dimensions.

| h | First s | Number of finite rows | Γ_h(3h+1) |
|---:|---:|---:|---:|
|10|31|61|208117665103847/219902325555200|
|11|34|67|397656139/419430400|
|12|37|73|8142470380511/8796093022208|
|13|40|79|203178246275047/219902325555200|
|14|43|85|100721504909287/109951162777600|
|15|46|92|9844899887967797173/10808639105689190400|

The frozen inputs are height-10-choices.json through height-15-choices.json. Run
`python verify_sequential_startup.py 15` from this directory to recompute all 457 rows and exact budgets. The parent h≤9 rooms are taken pointwise from the archived receipts, the improved separated lower rooms, and the exact height-three rows. At each step, the room is

Γ_h(s) = (W+2^h)/2^s + max(Γ_h(s+1), max_{3≤q<h} Γ_q(s−h+q+1), protected-mask reserve).

The endpoint uses the sparse-cone room 3/64. Ranks one and two are globally protected. A row’s price or reserve is independently recomputed for each of its five recorded gate types. The fingerprint gate uses the archived half-sum estimate. The other four use the finite-bin dual (or its second-moment bound) and require a strict upper bound below the window length W. The allcaps and separated gates use precise packed signed-word counts. Prefix gates recompile the C++ carry-pair checker from source and reconstruct every cap from the lower rooms. The bridge gate uses the all-words one-sided carry certificate from BRIDGE_CENTER_DIFFERENCES.md: it has zero exceptional differences and requires only ranks strictly smaller than the target. No numerical optimizer output or floating-point constant enters the replay.

Some finite rows use a non-dyadic W≤2^l. For these, low_prefix_windows.py uses a physical-span upper histogram. For binary words of length l, an arc of W low coordinates contains at most g(W,k)=#{0≤x<W: wt(x)≤k} acceptable words of weight at most k. Splitting an arc by parity proves the claim by induction. For W=2a the even and odd halves have length a; for W=2a+1 the halves have lengths a and a+1. The case where the odd half is longer is bounded by the other allocation because the increment g(a+1,k)−g(a,k) is at least its counterpart for k−1. The same parity argument works cyclically. At an edge of adjacent high blocks use the cheaper endpoint weight and this single cyclic-low bound. A center is at least B, while N<2A−base·B<(4−base)B. Consequently N−center<(3−base)B, and only the histogram up to this bound and the single negative edge is required. The exact dual then applies to the resulting larger histogram.

The output sequential-startup-through-15.json contains every reserve, window, charged upper bound, and result. These results complete the stated finite heights in the paper argument. The full catalog root and Lean proof remain open.
