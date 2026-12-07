# The diagonal is unconstrained by the odometer data alone

Fix an arbitrary binary sequence b. The following explicit array D_j(t) has one black cell at age zero, the usual speed-one light cone when read from the right, and both extreme cells black at every age. Its right-prefix orbit embeds the 2-adic odometer with exact record locations e_r=2r+1, upper and lower box dimension and Hausdorff dimension all 1/2. The center D_t(t) equals b(t) at every t≥9.

Write D_0(t)=1. For even indices j=2r with r≥1, start with the indicator t≡r (mod 2^r). When r≥4 and b(2r)=1, add by XOR the indicator t≡2r (mod 2^r). For odd indices j=2r+1 with r≥0, start with bit r of t. When r≥4 and b(2r+1)=1, add by XOR the indicator t≡2r+1 (mod 2^r).

An even column first turns on at t=r for the unmodified term. Its correction first turns on at 2r, because r≥4 implies 2r<2^r. An odd column first turns on at 2^r before correction, as required by right-edge speed; its correction first turns on at 2r+1. Thus D_j(t)=0 whenever j>2t, and D_(2t)(t)=1. At t=j≥9 every unmodified column is zero, and its designated correction yields exactly b(j). For any lag of 2-adic valuation r, all indices j≤2r depend on at most the first r time bits and stay fixed. The bit of index 2r+1 changes under every odd multiple of 2^r, while its correction uses fewer time bits and stays fixed. This proves the claimed metric and joint phase conclusions.

This comparison array omits the Rule 30 local update. With b identically zero it already disagrees with the genuine third row at right offset five. It therefore asserts no counterexample to the prize, and specifies why an argument from just these odometer and light-cone properties cannot determine the true center's density.
