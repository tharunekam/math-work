# Exact six-product test for positive differences

Let A be a strictly increasing list of n natural marks below 3W, and let B be a power of two strictly larger than n. The local full-witness example uses W = 2²⁵ and B = 4096. If a mark lies in block r, write a = rW+x with 0 ≤ x < W. Define

    F_r = Σ B^x                 over marks in block r
    R_r = Σ B^(W−1−x)           over marks in block r
    P_rs = F_r R_s              for 0 ≤ s ≤ r ≤ 2
    Q = B^W.

The coefficient at exponent e in the formal product before integer evaluation counts the ordered pairs of those two blocks with e = W−1+x−y. For each lower mark y and fixed e there is at most one eligible upper mark x, since its value is determined. Every coefficient is therefore at most n, including same-block diagonal coefficients. Because n < B, evaluating at B places these counts into the radix-B digits of the integer product with no carries.

For j in {0,1,2} define the integer

    H_j = Σ_{r−s=j} ⌊P_rs/Q⌋ + Σ_{r−s=j+1} (P_rs mod Q).

A pair contributing at e has signed gap (r−s−1)W+1+e. For e < W, its local digit belongs to bucket r−s−1. For e ≥ W, its local digit e−W belongs to bucket r−s. Consequently digit t of H_j equals the number of pairs with positive gap jW+1+t for 0 ≤ t < W. The three buckets ignore zero and negative gaps. Globally, fixing the lower mark and the positive gap still determines its upper mark uniquely, so the sum forming a bucket also creates no carries. All positive gaps lie in the three buckets.

Let M = (Q−1)/(B−1). In binary M has ones precisely at the low bit of every radix-B position in the bucket. Thus H_j AND M = H_j exactly when each of its digits is zero or one. Checking this equality on all three buckets proves that each positive difference belongs to at most one ordered pair. Conversely any repeated positive difference sets a forbidden digit bit. Positive-gap uniqueness is equivalent to the usual Sidon property with doubled summands permitted: if a+c=b+d with a<b, then d<c and b−a=c−d. Uniqueness forces a=d and b=c. Interchange the sides when a>b; if a=b, cancellation gives c=d. Conversely an equality of two positive differences can be rearranged into an equal pair sum.

The implementation forms the six products sequentially, splitting at W·log₂B bits. It packs the two operands for each product by setting the bits corresponding to the supplied marks. When a product has contributed to the relevant buckets, its storage can be freed. The process uses GMP. Its output measures this C++ program; no Lean evaluation or proof is implied.
