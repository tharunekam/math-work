# Exact single-arc retention when inserting a missing point in an infinite B_h row

For h≥2, let A be any infinite B_h subset of the nonnegative integers and let n∉A. There exists a B_h set X containing n for which the fraction of the first N elements of A lying in X tends to 1/D_h. The constants are
```
D₂=3, D₆=30,
D_h=(3h²+1)/4          when h is odd,
D_h=3h²/4+1            when 4 divides h,
D_h=3h²/4+4            when h≡2 mod 4 and h≥10.
```
In particular D₃=7. Each smaller positive limiting fraction can be realized as well. These constants are optimal among single open arcs whose positive dilations at orders one through h are disjoint. The unrestricted best retention constant for B_h rows is a separate question. Combined with [GreedyHalfOverlapAllOrders.md](GreedyHalfOverlapAllOrders.md), the least possible forcing threshold for the h=3 robust-containment property lies between 1/7 and 1/2.

## Why an arc gives an actual limiting rank fraction

Use an open circle arc I such that rI (the r-fold sum arc) and sI are disjoint for all distinct positive r,s≤h. Retain exactly those a∈A with a>n and (a−n)θ mod 1∈I, and adjoin n. Subtracting hn from equal h-sums, a positive number of retained terms cannot balance zero terms since a−n>0. Positive different term counts would put the common phase in disjoint sum arcs. Equal counts give equal old multisets by the B_h property (pad to order h). Thus the new set is B_h.

For almost every real θ the phases (a_k−n)θ are uniformly distributed as k→∞. For a nonzero integer frequency l, the squared L² norm over θ of N⁻¹Σ_{k≤N}exp(2πi l(a_k−n)θ) equals 1/N by orthogonality. At N=j² these norms squared are summable, so the averages tend to zero almost everywhere by Chebyshev and Borel–Cantelli. Since successive squares differ by o(j²) and terms have absolute value one, convergence holds for all N. Intersect over the countably many frequencies and use the Weyl criterion. Only finitely many sites a≤n were removed. The retained fraction consequently has actual limit |I|.

## The sharp arc problem

Write c for the center of I and w for its length; disjoint sum arcs imply hw<1. Arc rI has center rc and length rw. For each separation j=r−s>0, the largest value of r+s occurs at (h,h−j). Therefore the necessary and sufficient conditions on w are
```
w ≤ 2‖jc‖/(2h−j),                   1≤j<h,
```
where ‖·‖ is the circle distance to zero. Endpoints touching are allowed for open arcs.

Take adjacent reduced fractions a/b<e/f of the Farey sequence of order h−1, with c between them. Thus be−fa=1, b,f≤h−1, b+f≥h. Only the two endpoint terms can minimize the above ratios. Indeed for any integer p and 1≤q<h with p/q≤a/b, write (p,q)=i(a,b)−j(e,f) using the unimodular basis. Then i≥1,j≥0 and
```
qc−p=i(bc−a)+j(e−fc),
i(2h−b)+j(2h−f)−(2h−q)=2h(i−1)+2j(h−f)≥0.
```
For a fraction above e/f reverse the roles of the endpoints; there is no fraction with denominator less than h strictly between them. This also handles unreduced fractions. Thus the maximum possible w in this Farey interval occurs where (bc−a)/(2h−b)=(e−fc)/(2h−f). Multiplying the two unnormalized endpoint distances by f and b and adding gives 1. Hence
```
w_max=1/[h(b+f)−bf].
```
Every coprime pair b,f≤h−1 with b+f≥h occurs as adjacent denominators: solve be−fa=1 with fractions in [0,1]; any intermediate reduced fraction has denominator at least b+f. This includes b=f=1 at h=2. Consequently D_h=h²−max uv over positive u=h−b,v=h−f satisfying u+v≤h and gcd(h−u,h−v)=1.

For odd h take u=(h−1)/2,v=(h+1)/2, the largest possible product; the two denominators are consecutive. For h=2 choose u=v=1. For even h=2t≥4 the equal pair u=v=t is inadmissible. At even t the pair t−1,t+1 is coprime and realizes the next largest product t²−1. At odd t≥5, the pair t−1,t+1 consists of even denominators, while t−2,t+2 is coprime (both odd with difference 4). A pair of sum ≤2t−1 has product at most t(t−1)<t²−4. This gives D_h=3t²+4. At t=3 the asymmetric sum-5 pair u=2,v=3 gives product 6 and denominators 4,3, beating the product 5 on sum 6. For h=3 an explicit optimal arc is I=(2/7,3/7). Shorter subarcs of any maximizing arc provide every smaller retention.

The argument proves a bound simultaneously for every countably listed distinct integer row and every listed missing site (take one θ in the countable intersection).
