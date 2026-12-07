# A finite multiscale bound on the heavier half of fixed-width cells in every ordinary B₃ set

Let A be an ordinary B₃ set of integers, finite or infinite. Choose any integer origin z and any positive integer cell width T. For i≥1 let n_i count the sites in [z+iT,z+(i+1)T). For each positive dyadic m=2,4,8,... and u>0 put

    q_m(u) = m^{-1} |{1≤i≤m : n_i ≥ u T^{1/3}m^{-2/3}}|.

Here T^{1/3}m^{-2/3} is the number of sites per cell predicted by cubic growth at length mT. The following bound holds uniformly over all the data:

    Σ_m ∫₀^∞ 3u² (q_m(u)−1/2)_+² du ≤ 6.

In particular for every κ>0 and γ>0, at most 6 κ^{−3}γ^{−2} dyadic scales can have q_m(κ)≥1/2+γ. This holds even if the row stops before the last cell. For the (1/2+γ)-upper quantile v_m=sup{u>0:q_m(u)≥1/2+γ}, taken zero if empty, Σ_m v_m³≤6γ^{−2}. There is no assumption on lower density. All sites, including sites that repeat on the positive side of a representation, are counted with their ordinary multiplicities.

## One budget for all scales

For each m take all ordered pairs of positive cell indices i,j with k=i+j in (m/2,m]. Each product of cells supplies n_i n_j n_k ordered site triples (a,b,c). The index of c is strictly greater than both other indices, so c differs from a and b. The signed output a+b−c lies in the fixed integer interval [z−T+1,z+2T−2], which has 3T−2 integers. Given an output, at most two ordered proper triples occur in an ordinary B₃ set. Indeed a+b−c=a'+b'−c' yields equality of multisets {a,b,c'} and {a',b',c}; since c differs from a,b it must equal c', leaving the positive pair determined. At most one scale uses a given k, and the three site coordinates determine the cell indices. Thus

    Σ_m Σ_{i+j=k, m/2<k≤m} n_i n_j n_k ≤ 2(3T−2).

The same statement holds for any subset of the indicated scales and for any disjoint selection of possible output-cell indices k, irrespective of lattice origin z.

## Sharp local Schur-triple count in the terminal half

Let S⊂{1,...,2r} have size r+e with e>0. Its e largest elements c_k, kth from the top (1≤k≤e), are in (r,2r]. There are r+e−k elements of S strictly below c_k, and c_k≤2r−k+1. Reflect those smaller elements in the interval {1,...,c_k−1} by a↦c_k−a. The intersection with the original elements has size at least

    2(r+e−k)−(c_k−1) ≥ 2e−k.

This counts ordered pairs adding to c_k, including the possible diagonal. Their sum over those targets is at least (3e²−e)/2≥e². The sharper formula is attained by S={1,...,r}∪{2r−e+1,...,2r}. For c=2r−j with 0≤j<e there are j+1 low-low pairs, 2(e−1−j) ordered high-low pairs and zero high-high pairs. Thus the finite counting constant is sharp for a general mask of heavy cells; the global packing need not be simultaneously sharp.

## Integrating the finite bound

At threshold λ>0 call a cell heavy if n_i≥λ. Each valid ordered cell triple contributes min(n_i,n_j,n_k)^3 to the layer integral ∫3λ² times the number of all-heavy triples. This is at most the triple's actual weight n_i n_j n_k. On a scale m the Schur estimate yields at least m²(q_m(u)−1/2)_+² all-heavy triples at λ=u T^{1/3}m^{−2/3}. In the integral the substitution 3λ²dλ=3u² T m^{−2}du cancels m². Sum over the scales and use the proper-signed budget divided by T. The exact right side can be taken as 6−4/T. Monotonicity in the threshold gives both corollaries. If one retains the exact mask count, replace (q−1/2)_+² by (3s²−s/m)/2 with s=(q−1/2)_+; this also integrates to at most 6−4/T.

For example, if a genuine B₃ row has ≍(mT)^{1/3} sites throughout a macroscopic prefix, those sites can still concentrate in fewer than half of its cells. The estimate forces such concentration on most of a long run of dyadic scales at the same width. It does not exclude the concentrated possibility required to settle the original problem.
