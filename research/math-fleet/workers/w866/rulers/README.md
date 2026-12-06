# Consecutive Sidon witnesses of orders 314 through 513

For every integer m from 314 through 513, a consecutive block of one of 22 explicit integer Sidon rulers has m marks in [1, (m−1)²−811]. The tightest size in this multiplier search was 318. The coordinates, cut offsets and widths are in explicit-rulers.json. The generator checks every positive difference and every unordered pair sum independently for each of the 200 crops. It counted 17,390,200 positive differences and 17,472,900 unordered sums.

The construction uses prime-order rows of the immutable W91 phase archive (Git blob b80f6ae55dead386620b39adc1cc1dea74b710ef). To reproduce it, run `python3 construct_rulers.py fifth-phases-65536.txt explicit-rulers.json`. The integer certificates can also be checked without using the field construction.

The resulting finite inequality is h(N) ≥ floor(√(N+811))+1 on [97,158,262,357]. Taking the weaker shift 5 extends the preceding contiguous result through 263,163. These follow by taking m=floor(√(N+c))+1 with c respectively 811 or 5, then using monotonicity in the interval length. The new text and coordinates are a computational certificate pending the pinned Lean kernel run. The all-N subpower error remains open.
