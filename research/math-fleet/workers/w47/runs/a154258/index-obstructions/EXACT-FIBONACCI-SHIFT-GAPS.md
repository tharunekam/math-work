# Consecutive admissible Fibonacci shifts with a gap of linear size

Let S be all shifts F_s+F_t² with s,t≥2 and at least one of F_s,F_t odd. For every k≥3 the following are consecutive, distinct elements of S:

    A_k = F_(2k) − F_(k−1)² = F_(2k−2)+F_k²,
    B_k+1 = F_(2k)+1 = F_(2k)+F_2².

In fact there is no shift at all in (A_k,B_k], even when the oddness condition on the two Fibonacci terms is dropped. Thus for every input A_k<n≤B_k any actual representation has p≥n−A_k. At n=B_k every prime summand is at least F_(k−1)², and F_(k−1)²/B_k tends to 1/(√5 φ²), approximately 0.17082039. Over the upper half of each whole interval, every prime summand is at least n/16. These intervals have positive lower natural density. This is a pointwise necessary condition on all representations in explicit full intervals.

## Exact integer proof

Put a=F_(k−1), b=F_k, c=F_(k−2). Then b=a+c, 0<c≤a≤2c. The Fibonacci addition formula gives

    F_(2k−2)=a²+2ac,   F_(2k−1)=a²+b²,   B_k=b²+2ab.

It follows that A_k=F_(2k−2)+b²=B_k−a². Monotonicity deals with all index pairs by four cases.

* If s≥2k, positivity of the squared Fibonacci term gives a shift at least B_k+1.
* If t≥k+1, then F_(k+1)²=(a+b)²=B_k+a²; the shift exceeds B_k.
* For s≤2k−2 and t≤k, the shift is at most F_(2k−2)+b²=A_k.
* Otherwise s=2k−1 and t≤k. For t=k, the shift is a²+2b²=B_k+c²>B_k. For t≤k−1 the shift is at most 2a²+b²≤a²+2ac+b²=A_k since a≤2c.

F_i is even exactly when 3 divides i. The lower endpoint uses indices 2k−2 and k, which cannot both be divisible by 3. The upper endpoint uses t=2. Both endpoints therefore meet the original admissibility condition. For the uniform ratio, b≤2a gives B_k=b²+2ab≤8a². If 2(n−A_k)≥a², any representation has p≥a²/2≥B_k/16≥n/16. Binet gives the claimed limit. The interval lengths on this half are asymptotically a positive constant times B_k; B_(k+1)/B_k tends to φ². The last complete such interval below any large Y has length bounded below by a fixed positive multiple of Y. In both parities these conclusions hold by intersecting the full intervals with the desired parity. They do not assert that any fixed one of the endpoints is represented.

## Gaps inside an arbitrary interval

There is also an absolute c>0 such that every real interval [Y,Y+H] with sufficiently large H and Y≥H has an integer subinterval of length at least cH on which all representations have p≥cH. This conclusion does not require the asymptotic positions of the endpoints above. Any raw shift in [Y,Y+H] has a summand in [Y/2,2Y]. Both summand sequences double at least every two indices, so the possible large summands occupy a bounded number of index rows or columns. For each such fixed center the free summand lies in an interval of length H. There are O(1) possible free terms larger than H in it: its positive part above H has endpoints with ratio at most two whenever nonempty. Values between εH and H occupy O(1+log(1/ε)) indices, and all smaller values fit one band of width εH after translation. Thus O(1+log(1/ε)) intervals of length εH cover all shifts in [Y,Y+H], with an absolute implied constant. Fix ε small enough that these bands cover at most half the total length. Their complement has a component of length at least a fixed multiple of H. In the top half of that component, any shift strictly below n must lie at least half its length below n. Rounding endpoints changes only an absolute constant. This proves the assertion for every location Y≥H.

For a further joint consequence, the supported progression and high-multiplicity argument works on each fixed-proportion window in the upper halves of (A_k,B_k], with constants adjusted to that proportion. On a positive lower density of inputs in any initial supported progression every representation has p≥n/16 and a matching of logarithmically many witnesses exists there. The prime-number arguments are only needed for this last existence assertion. The exact gap itself is elementary.
