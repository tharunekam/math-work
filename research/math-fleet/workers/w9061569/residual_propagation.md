# G19 near-saturation residual propagation

## Universal theorem

For a simple C4-free graph let A be its adjacency, g=A1, P=A², d=min g, D=max g. For integral w and q with g^T w=Nq, define z=Aw-q1, E=w^T P w-Nq²=||z||², y=Pw-qg=Az. Then z has zero sum and E is even. If M is the common mass of its positive and negative parts, 2M<=E by integer |z_i|<=z_i². Since P has diagonal g and offdiagonals in {0,1}, the negative offdiagonal contribution to z^T P z is at least -2M², the positive contribution at most 2M²-E. Hence

    d E-E²/2 <= ||Pw-qg||² <= (D-1) E+E²/2,
    ||Pw-qg||_infty <= E/2.

For E=2, z=e_a-e_b, y=A_a-A_b, and ||y||²=g_a+g_b-2P_ab. Also y_a=-A_ab and y_b=A_ab. In the regular case the second norm is 2k or 2k-2. This is a new propagation condition after the previous hollow parity-gap test; no regularity needed for the universal bound.

## All-offset separating family

Fix c>=0, t=2c+3. Take unbounded odd primes b and k=b-t positive even. On X x F_b, X any k distinct nonzero field elements, let L0 be the leave with cliques in each fiber and t cross matchings per pair i!=j: z-y=a i j(j-i), a=1,...,t. The shifts are distinct, negate when interchanging the fibers, and L0 has degree b-1+t(k-1)=N-1-k(k-1), N=bk. Set P0=(k-1)I+J-L0. Each fiber indicator has image k1 under P0.

Pair the k fibers. Within each pair i,j choose s outside its t cross shifts and four vertices A=(i,0),B=(i,1),C=(j,s),D=(j,s+1). Delete AB,CD from L0 and insert AC,BD. Let L be the result and P=(k-1)I+J-L. It is a regular prescribed Gram with diagonal k, 0/1 offdiagonal, row sum k². For any one fiber indicator w, q=1, E=2, and Pw-k1 equals +1 on its two affected vertices and -1 on its paired fiber's two affected vertices; zero elsewhere. Its squared norm is 4, violating 2k-2 for k>=4.

### Spectral estimate and PSD

On the nonzero second-coordinate Fourier frequency f, the cross-fiber part T of L0 is the sum of t compressions of H-I, where H_ij=exp(2 pi i f a i j(j-i)/b), i,j in F_b. Each full H is Hermitian. HH* has diagonal b and offdiagonal magnitude sqrt(b), since the inner product of two distinct rows is a quadratic Gauss sum with nonzero quadratic coefficient f a(i-i'). Squaring its absolute value and grouping by index difference yields b (nonzero differences give zero geometric sums). The absolute row sum bound on HH* yields ||H||<=sqrt(b+(b-1)sqrt(b)). Compression cannot increase this norm. Thus on the space of within-fiber zero-sum vectors, ||T||<=S=t(1+sqrt(b+(b-1)sqrt(b))) and P0=kI-T. On fiber-constant vectors P0-(k²/N)J vanishes.

For the switch, the change in quadratic form is 2u v=((u+v)²-(u-v)²)/2 with u=x_A-x_D and v=x_B-x_C. The difference u-v vanishes on fiber constants and its square is at most four times the within-fiber squared deviations on its four vertices. Switches are disjoint. Consequently

    x^T(P-(k²/N)J)x >= (k-S-2)||x_perp||² + (1/2) sum_pairs (u+v)².

Require k-S-2>=2k/3 and k>=3b/4, true for sufficiently large primes since S=O_t(b^(3/4)). This proves PSD. Require also k>=(c+1)²; then N-(k+c+1)²=k-(c+1)²>=0 and (k+c+3)²-N=3k+(c+3)²>0.

### All W103 rounded indicator inequalities pass

Credit W103 for the original rounded inequality E>=N r(1-r), r=frac(sum w/b). For an indicator w, decompose w=v+z with v the majority 0/1 value in each fiber, and z the signed minority entries. Write p,m for total positive and negative minority masses, X0=p+m, D0=p-m. Then ||w_perp||²>=X0/2. If X0>=k, the spectral estimate gives E>=k²/3>=N/4, proving the cut.

Otherwise X0<=k-1, |D0|<=b, and the target is k|D0|-(k/b)D0². The centered P0 kills v; its energy on z is kX0 plus same-sign offdiagonal contributions minus opposite-sign contributions, minus (k/b)D0². For switched fiber pairs with the same majority the correction on w equals that on z, and their same-sign contributions remain nonnegative since P has nonnegative offdiagonal entries. For opposite-majority pairs the original negative contribution globally is at worst -2pm. The switch correction on w is at least -2; it can be negative only when both fibers are partial, since a constant fiber gives u,v of the same weak sign. At most min(p,m) opposite-majority pairs are partial on both sides. Therefore

    E >= k(p+m)-2pm-2min(p,m)-(k/b)D0²
      >= k|D0|-(k/b)D0²

by max(p,m)<=k-1. All indicators pass, without exhaustive enumeration.

### All earlier integer parity-gap tests pass

For integral w with sum w=bq and q odd, E>=2. If a fiber is nonconstant, its variance sum is at least (b-1)/b, by the pair-difference formula and at least b-1 nonzero integer pair differences. The spectral lower bound exceeds 2. If fiber-constant, with integral values a_i, then sum_i a_i=q odd, so some paired difference is odd; the energy is exactly 2 sum_pairs(a_i-a_j)²>=2. Individual fiber indicators attain 2, rather than failing that previous test.

The constructed P is singular, so its determinant is zero; no nontrivial determinant separation is claimed. We do not assert a rectangular binary factor, a binary symmetric root, or passage of every signed rounded norm test. This excludes prescribed leaves at unbounded actual H2 orders for each c, not arbitrary leaves at those orders.

## Exact replay

The executed Python audit used 198 genuine graph controls (179 irregular), 11,706 integral zero-sum energy checks, 4,163 actual incidence-weight checks, and 167 sharp lower-bound cases with d>=2. It tested 64 fiber images across eight small explicit switched candidates, 800 switch identities, 1,454 exact quadratic Gauss coefficient distributions and 338,350 integer minority inequalities. 101 symbolic large parameter certificates (offsets 0..100) use exact integer upper bounds on the spectral estimate. At c=0, b=20743,k=20740,N=430209820,S<=5226,k-S-2>=15512; E=2, second energy 4 versus required >=41478. These large examples are specified by formulas, not dense matrix enumeration.

Repeat execution produced byte-identical JSON.
Full local proof SHA256 53e7135ffdd9b838b20c8a95775340fc34fc0fa185eb6c86ffec9100457afed9
Audit source SHA256 9681b2280f00d0bd86ed2a44333e7f0a1461fdd964a5edee436b6c7972e3597c
Audit JSON SHA256 fa1bf6f77ebfd61917023434ccbcf6428d3ecaeb28dbec76744f8c3c7bbf514a
Lean candidate: regular/ResidualPropagation.lean; four scalar auxiliary declarations, strict run 48450823189, queued on inspection. No graph-level kernel verification yet.
