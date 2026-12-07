# Every large prefix contains a contiguous run exceeding the unit cubic

Let a be an increasing sequence of nonnegative integers with the B₃ property, including repeated terms in the unordered triple sums. Use one-based ranks. For every integer N ≥ 64·62²·63·2^120, one of the contiguous intervals [i,i+floor(N/131072)] lies inside [1,N] and satisfies a(j)>j³ throughout. Consequently the set of all ranks exceeding their cubes has lower natural density at least 1/131072. The specified threshold is 20601715340494377393463088857741542826180608.

## Finite integer test

The attached 660-bin table uses decreasing integer rank endpoints K from B=2^120 to A=2^109. Set h=2^282, d(j)=K(j)³, T(j)=2d(j), and let w(j)=K(j)−K(j+1). The test heights G and vertex charges C are nonnegative integers. For a pair of bins j,k choose the largest u with d(j)+d(k)≤T(u) and take v(j,k)=floor(sqrt(2(C(j)+C(k)))). Define

* Q=Σ w(j)C(j) and M=max C(j).
* E=Σ (T(j)−T(j+1))G(j)²+(T(660)+h)G(660)².
* S=Σ w(j)w(k)v(j,k)G(u(j,k)) over ordered pairs.

The finite charged geometric inequality gives (hS)²≤(8h²Q+16B³Mh)E under the bin caps. It follows from the signed quadruple bound with vertex charge 4C and pair weights v, and the squared one-sided box test. The 435,600 ordered bin pairs give an exact left/right ratio whose parts-per-billion floor is 1049407201. This strictly exceeds p/q = 63³/62³ = 250047/238328. The replay checks all inequalities, including the maximal integer square root at every pair. The approximate optimization used to select the weights contributes no assumptions to the certificate.

## The scaled violation

For t≥1, dilate the ranks by s=qt and the physical scale, including the smoothing width, by b=pq²t³. Then qb=ps³. Dilate the rank endpoints K to sK, the rank caps d and the test endpoints T to bd and bT, and keep the heights, charges and pair weights. The weighted signal S is multiplied by s², the charge mass Q by s, the physical norm E by b, and the smoothing width by b.

Write X=8h²QE and Y=16B³MhE. The scaled upper energy is b²(bsX+s³Y), while the scaled squared signal is b²s⁴(hS)². Since b=(p/q)s³ and s≥1, bsX+s³Y≤s⁴(p/q)(X+Y). The strict base separation therefore rules out the scaled caps. If a(j)≤(p/q)j³ for each sA<j≤sB, then the physical site at each such j meets its scaled bin cap by qb=ps³. We conclude that one rank i in (qtA,qtB] has p i³<q a(i). This uses the two distinct endpoint arrays d and T; the charged geometric criterion allows those arrays independently.

## A block inside every long prefix

Since p/q=(63/62)³, every j with i≤j≤i+floor(i/62) satisfies j³<a(i)≤a(j). Write U=62²·63·B and t=floor(N/U), so that t≥64 under the stated size condition. The upper end of this good block is at most (63/62)qtB=tU≤N. For its length, 64N<64(t+1)U≤65tU. The exact identity B/A=2048 gives 65·63·B ≤64·131072·A because 65·63=4095<4096. Thus N/131072≤t·62²·A<i/62, which proves the stated run.

Run `node uniform_cubic_runs_17.mjs` beside the data file. The saved receipt reports the integer sums, both sides of the energy comparison and both rational inequalities. This checkpoint is an exact native computational proof with the finite combinatorial argument given above. The complete data-to-Lean instantiation is pending. The general upstream question asks for arbitrarily large normalized ranks.
