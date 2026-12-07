# Six prime rows force a linear upper-tail deviation

For each prime p≤n let r_p∈{1,...,p} be its first hit in slots X+1,X+2,..., with X uniform modulo the primorial. Let W_n be the first slot count allowing distinct representatives for all prime rows. Then, for all sufficiently large n,

    P(W_n > floor(9n/4)) ≫ 1/(n (log n)^6).

In particular with L=n^(2/3)(log n)^(2/3), for every fixed real r>3,

    E [((W_n−2n)/L)_+^r] ≫_r n^(r/3−1)/(log n)^(6+2r/3) → ∞.

The absolute moments of the signed, normalized deficit therefore diverge for every r>3. Together with the upper-moment result, this makes 3 the exact boundary for convergence of the absolute moments of this random matching time.

## Many deterministic witnesses

Let A=[3n/4,4n/5]∩Z, B=[33n/20,17n/10]∩Z. Join x∈A to u∈B if u−x is prime. Every such prime is between 17n/20 and 19n/20. The graph has e≫n²/log n edges. Indeed all pairs with x∈[.75n,.76n] and p prime in [.90n,.91n] give distinct admissible edges (x,x+p), and the ordinary prime number theorem supplies ≫n/log n such primes.

Let c(x,x') be the number of common upper neighbors of distinct x,x'∈A. Its sum over ordered x≠x' is the sum of d(u)(d(u)−1) over u∈B. By Cauchy–Schwarz this is ≥e²/|B|−e≫n³/log² n. Thus the average common-neighbor count is ≫n/log² n. The sum of c(c−1)(c−2) over these pairs is ≫n⁵/log⁶ n. For instance on c≥4 the falling product is ≥c³/4, removing c<4 changes the sum of c by O(n²), and convexity gives the assertion. Dividing by 2!3! yields that many unordered distinct-site copies of K_{2,3}.

Discard copies whose six lengths repeat a prime. A repeated length would satisfy u_i−x_a=u_j−x_b with i≠j and a≠b, since all sites on either side are distinct. For each such index pair the one nontrivial linear relation fixes one of the five site coordinates once the other four are given. There are O(n⁴) such bad copies altogether, negligible compared with n⁵/log⁶ n.

## A copy is a Hall obstruction in the full interval

Take H=floor(9n/4). For any admissible edge (x,u) with p=u−x, one has x≤p, so r_p=x is a valid first hit. The second hit is u and the third hit is x+2p≥(.75+2·.85)n>H. Therefore this prime's entire positive row through H consists of precisely these two endpoints. If all six edges of any retained copy have their prescribed first hits, six distinct rows share just five available sites. This obstructs the unrestricted prime-row matching, even if every other row is ignored.

Let Z count retained copies realized this way. For any one copy F, the event E_F of realization has probability ∏_(p∈F) 1/p, since the six labels differ. This probability lies between n^(−6) and (17n/20)^(−6). Consequently EZ≫1/(n log⁶ n), while the crude O(n⁵) configuration count gives EZ=O(1/n).

## Overlap bound

Fix F, conditional on E_F. All other prime labels retain independent uniform first hits. Copies F' using wholly different labels contribute at most EZ to the conditional expected count. If they share a prime, compatibility forces that shared edge to have the identical left endpoint because it is the prime's specified first hit; its prime length then fixes the identical right endpoint as well.

For any k≥1 shared labels, choose the shared edges and their correspondences in boundedly many ways. Let v denote the number of incident site coordinates in their common subgraph. These v coordinates are fixed, so there are at most O(n^(5−v)) choices of the remaining sites for F'. The remaining 6−k labels of compatible copies are fresh, hence contribute conditional probability O(n^(−(6−k))). The total is O(n^(k−v−1)) for each choice of overlap type.

Every proper edge subgraph of K_{2,3} has k≤v (vertices counted only if incident). Indeed removing any edge leaves a connected unicyclic graph, whose subgraphs all have at most as many edges as vertices. For k<6 the bound is thus O(1/n). For all six shared edges F' is F, given unordered sites. Incompatible assignments have probability zero. We have shown uniformly that E[Z | E_F]≤1+O(1/n). Summing P(E_F) E[Z | E_F] gives E[Z²]≤(1+O(1/n))EZ. The second moment inequality now gives P(Z>0)≥(1−O(1/n))EZ, which proves the tail estimate.

Since W_n>floor(9n/4) implies W_n−2n≥n/4, the claimed moment lower bound follows on dividing by L^r. The probability estimate concerns an ensemble of offsets and allows each witness to select only six prime labels among all primes up to n.
