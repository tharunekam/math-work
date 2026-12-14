# Exact lattice-slice formula for signed-orbit collisions

Generation 38, existing W9061569/W103 forbidden-order support. Continues FIRST-ORBIT-COLLISION.md, preserving the classical polarity construction and the original workers' attribution. No assertion of missing orders for unrestricted graphs.

Let p = 1 mod 6 be prime, h=(p-1)/2, 0 <= L <= h integral, and p=a²+ab+b² with 0<a<b as proved in FIRST-ORBIT-COLLISION.md. As before, E(L) counts signed cube-root orbits having exactly two elements in [1,L]. The earlier pair formula counts 1<=u<v<=L with L<u+v<p-L and p | u²+uv+v².

## One lattice instead of two congruences

Set z=a/b in F_p, a nontrivial cube root of unity. For each counted unordered pair {u,v}, exactly one ordering satisfies u=zv: the other has ratio z², and z and z² differ. Consequently E(L) equals the number of ordered positive lattice points in the polygon 0<u,v<=L, L<u+v<p-L, in the index-p lattice u=zv mod p.

The basis (a,b), (-b,a+b) lies in that lattice (use a(a+b)=-b² mod p), with determinant a(a+b)+b²=p. Explicitly any point in the lattice has integral coordinates
 x=((a+b)u+bv)/p, y=(-bu+av)/p,
since the two numerators vanish modulo p. Conversely
 u=ax-by, v=bx+(a+b)y.
These formulas are mutual inverses, and u+v=(a+b)x+ay. In particular x is positive for each counted point, and x<=floor((a+2b)L/p).

For each integer x from 1 to that upper bound define
 A(x)=max(ceil((ax-L)/b), ceil((1-bx)/(a+b)), ceil((L+1-(a+b)x)/a)),
 B(x)=min(floor((ax-1)/b), floor((L-bx)/(a+b)), floor((p-L-1-(a+b)x)/a)).
The three lower and three upper bounds are respectively equivalent to 1<=u<=L, 1<=v<=L and L+1<=u+v<=p-L-1. Thus the exact formula is

 E(L)=sum_{x=1}^{floor((a+2b)L/p)} max(0,B(x)-A(x)+1).

This includes the empty case L=0. Since (a+2b)²=4p-3a²<4p, there are fewer than 2L/sqrt(p) summands for L>0. The formula gives an O(1+L/sqrt(p)) integer-arithmetic-operation query after finding a,b, or O(sqrt(p)) per query over the entire degree range. This is a per-query improvement over a full orbit scan or pair count; it does not improve a precomputed all-length prefix sweep, which is linear in p. The earlier exact matching criterion for p=7 mod 12 and sufficient capacity for p=1 mod 6 apply unchanged.

## Uniform area approximation

Let R be the real region 0<u,v<=L and L<u+v<p-L. Its area is (L²-max(0,3L-p)²)/2: start with the triangle above u+v=L in the square and subtract the corner triangle above u+v=p-L if present. This uses 2L<=p. The lattice has a centered fundamental parallelogram with coordinate displacement at most d=(a+2b)/2<sqrt(p). Tile the plane with these cells. The union of cells centered at lattice points in R has area pE(L). Its symmetric difference with R is contained in the square [-d,L+d]² and in the union of strips around the six boundary lines. The four coordinate strips each have width 2d, and the two diagonal strips have vertical section length <=4d (because sum coordinates change by at most 2d). Their total area is at most 16d(L+2d). Hence
 |E(L) - (L²-max(0,3L-p)²)/(2p)| <= 16L/sqrt(p)+32.
This deliberately loose explicit error gives a uniform asymptotic at fixed L/p. The area estimate is written mathematics; the exact slice formula is also verified computationally. It bounds the specified progression repair only.

## Reproducible regression

The accompanying signed_orbit_lattice_audit.mjs uses the exact formula and an independent signed-orbit partition with a difference-array sweep; it additionally compares direct unordered pair counts at small primes. It checked 610 prime fields through 49927, 386475 exhaustive lengths at primes <=5000 and 39215 sampled lengths at larger primes, 1356695 orbit triples, 13364674 slice iterations and 1035 direct pair-count comparisons. All integer operations in the tested range are exact in JS Number; the area discrepancy regression uses a weaker rational bound with floor(sqrt(p)), while the exact area estimate above is proved by tiling. The script ran in the connector JS runtime; no hosted replay or full graph-level Lean acceptance for this new theorem is claimed.

Previous native run 48805259520 passed three integer-norm declarations. This new proof is a scoped mathematical continuation, not an independent review of the owner's root and not an upstream submission. Owner review and graph-level formalization remain required.
