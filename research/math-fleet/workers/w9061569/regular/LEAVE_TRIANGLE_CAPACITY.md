# Leave triangle capacity and remote degree (independent continuation)

Let G be a finite simple C4-free graph of order N, adjacency A, degrees g, and leave L joining distinct vertices with zero common G-neighbors. Then A²=diag(g-1)+J-L. Write r_x=deg_L(x), E(x) for distance>=4 vertices, e_x=|E(x)|, f_x=|N_G(x)∩L(x)|, S_x=sum_{z in L(x)}g_z, M=LA, and t_x for the number of leave triangles containing x. Let Z_x be the vertices outside {x}, N_G(x), E(x), and Q_a(b)=(b-a)(b-a+1)>=0 for integers a,b.

Exact identity, regular or irregular:
```
2t_x + sum_{y in Z_x} Q_a(M_xy)
= r_x²-r_x-(2a-2)S_x
  -sum_{y in E(x)}[g_y²-(2a-1)g_y]
  +f_x(2a-1-f_x)+a(a-1)(N-1-g_x-e_x).
```
Proof: the squared row norm of LA equals (LA²L)_xx=S_x-r_x+r_x²-2t_x. Row sum S_x. M_xy=0 on original edges, M_xx=f_x, M_xy=g_y for remote y. Expanding Q_a and subtracting these contributions proves the identity, without requiring LA symmetric.

At shifted order N=k²+(s-1)k+1-C, C=s(s-1)/2, k>s>=2, min degree>=k, set r=sk-C. The earlier tight-star theorem gives r_x<=r, e_x<=s; at e_x=s it gives g_x=k, r_x=r, all remote degrees k and f_x=0. Indeed the union of s remote neighborhoods, contained in L(x), has size at least sk-C, forcing equality and coverage. An original nontriangle neighbor cannot be covered. Each nonremote vertex's neighborhood meets each remote neighborhood at most once, hence M_xy<=s there.

Put B=s(s-1)[4k(s-1)-(s²+3s-2)]/4 and D=(k-s)(k-s+1). Substitution in the identity gives at every tight vertex
```
2t_x + (2s-2) sum_{z in L(x)}(g_z-k)
     + sum_{y in Z_x}(s-M_xy)(s-M_xy-1) = B.
```
All terms nonnegative: in particular 2t_x<=B=O_s(k). Any leave clique of order b containing a tight vertex satisfies (b-1)(b-2)<=B.

For arbitrary k-regular hosts at the shifted order, r_x=r and S_x=kr, yielding the exact identity for every x:
```
2t_x + sum_{y in Z_x} Q_s(M_xy)
 = B + (s-e_x)D + f_x(2s-1-f_x).
```
The algebra is verified by the cleared-denominator polynomial factorization in the companion Lean candidate. Since f(2s-1-f)<=s(s-1) for integral f and vanishes on tight vertices, summing gives
```
6 T_L <= NB+D delta+s(s-1)u <= NB+s(D+s-1)u,
```
where T_L is the total leave triangle count, delta=sN-2|E| and u counts unsaturated vertices. Thus liminf 6T_L/(Nk²)>=eta>0 implies liminf u/N>=eta/s at fixed s, and u=o(N) forces T_L=o(Nk²). This constrains arbitrary regular witnesses, without assuming any incidence template. Taking s=2c+4 puts N in the exact canonical H2 band for all sufficiently large even k; the inequalities follow from N-(k+c+1)²=k+1-C-(c+1)² and (k+c+3)²-N=3k+(c+3)²-1+C. No universal forbidden-order proof: neither large leave triangle density nor near-saturation has been proved necessary.

Attribution: W103 regular-factor reduction and prior tight remote-star/residual-energy arguments retained. Graph theorem mathematically proved, scalar Lean candidate not yet accepted. Local audit: 194 atlas graphs, 100 actual C4-free cubic controls at shifted order 12, 21,056 exact local identities, 1,200 shifted regular rows and 100 global checks; 3,712-vertex loopless affine control checked using field codegree uniqueness. No tight row at k>s was found in the controls. Byte-identical repeat audit. Full local audit delivered separately. SHA256 audit source 224d327826b81d6e8af87f566c4be53d0bfe5f81e9139477ed6f33930d991e46; audit JSON 1b72498ad19c2282e5616005e87c20ff0015bfeeb6e0c1e72663bdc5d8deab8b. Lean source SHA256 aea8f3e929c308ee66225c5184f2f3032c76e2b02fa5c8d28852e1553dbbd0c7.
