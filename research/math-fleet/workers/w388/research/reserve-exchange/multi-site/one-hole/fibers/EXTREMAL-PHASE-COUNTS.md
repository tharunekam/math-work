# Exact counts of extreme wheel configurations under row deletion

Let P be squarefree and let J≥1 be the number of integer sites in the interval. For M dividing P, write N_i(M,J) for the number of t modulo M for which exactly i of t,t+1,…,t+J−1 are coprime to M. Put r=min{i:N_i(P,J)>0} and suppose r≥1. Each origin is equivalent by CRT to the choice of the zero row translated separately at every prime. A private site has just one owner among the prime rows. When P is the primorial and J=Y(x)+1, we have r=1: every such interval contains a unit, and placing the interval strictly after one endpoint of a maximum unit gap puts just its other endpoint inside it.

## Several deleted rows

Take a set R of k prime divisors of P and put M=P/∏_{q∈R}q. An old origin modulo M has a residual set U of indices in [0,J−1]. One may fill min(k,|U|) of them with distinct deleted labels, so |U|≥k+r. If |U|=k+r, no two of these sites share a class at any q∈R. Otherwise use q on the pair and the other k−1 rows on k−1 of the remaining sites, leaving at most r−1 sites in an actual CRT lift. This contradicts the definition of r.

For this tight value of |U|, precisely (k+r)!/r! lifts attain r surviving sites. Select an ordered list of k distinct sites of U, give each deleted prime its associated site, and leave the complementary r sites untouched. A residue at any one prime can hit at most one of U, so every attaining lift is counted exactly once. In such a lift every row of R has exactly one private site, and no site is jointly owned exclusively by a subset of R of size at least two. Conversely removing R from an extremal lift with these two properties exposes exactly r+k sites. Multiplying by the number of old origins gives

    # extremal origins clean for the specified R = (r+k)!/r! · N_(r+k)(M,J).

In particular, under the uniform law on extremal origins, the expected number of rows with precisely one private site is (r+1) times the sum of N_(r+1)(P/q,J) over q dividing P, divided by N_r(P,J). This is an exact count over phases. The tight-fiber permutation argument is the same one used in W388's earlier PrivateRepairMultiplicity.md; the identity here sums it over the smaller wheel.

## Exact two-row count including shared sites

For distinct p,q dividing P with pq≥J write M=P/pq. At an old origin β let a_β count the residue classes modulo p that contain exactly two points of U, and let b_β be the corresponding count at q. Then

    # extremal origins in which p and q each own exactly one private site
      = (r+2)(r+1) N_(r+2)(M,J) + Σ_{β: |U|=r+3} a_β b_β.

Removing the two rows exposes their two private sites plus at most one jointly owned site. There is at most one because any two sites in the same joint class differ by a multiple of pq and their distance is at most J−1. The first term is therefore the entire contribution from |U|=r+2.

If |U|=r+3, every single class at either row contains at most two old sites. With three, the other row could cover at least one further site if there were any, contradicting the minimum r. Each p-doubleton must intersect every q-doubleton: a disjoint pair of doubletons would cover four sites. Their intersection is exactly one site by the joint-class condition. Any choice of a doubleton on each side thus gives one globally private site at each row and exactly r surviving sites. Conversely any two-singleton lift in this case has selected a doubleton at both rows. This proves the second term. When it is nonzero, a_β,b_β≤2, since the doubletons in one partition are disjoint and must all meet any doubleton from the other. A summand can therefore be 1, 2 or 4.

For odd p,q with 2|M, a summand 4 forces J−1≥2(p+q). Its two doubletons on each side give a full 2×2 grid of four sites. The difference between the two diagonal sums is divisible by pq (both residue partitions cancel), and is even because all sites survive one parity. Its absolute value is at most 2(J−1)<2pq, so the two sums are equal. The grid forms an additive parallelogram whose nonzero horizontal and vertical steps are multiples of 2p and 2q in some order. Its diameter is the sum of those two absolute step sizes.

The extra term can occur in an ordinary interval. At P=6, J=4, r=1, p=2, q=3, the unique old origin has two doubletons modulo 2 and one modulo 3. There are two extremal lifts in which both rows are singleton-private and no tight-fiber contribution.

## Reading the normalization from the reduced-residue gaps

At J equal to the largest gap between consecutive units modulo P, each unit u with left and right gaps g₋,g₊ can be the sole observed survivor at exactly max(0,g₋+g₊−J) distinct origins. Indeed its one-based index h in a J-site window must obey J+1−g₊≤h≤g₋. Summing over u gives the denominator N₁(P,J) in the mean formula above, including seam crossings by periodic indexing. More generally, if a_i is the increasing bi-infinite periodic lift of the unit sequence, the number of length-J windows whose exact positive survivor block is a_i,…,a_(i+k−1) is

    max(0, min(a_i,a_(i+k)−J) − max(a_(i−1),a_(i+k−1)−J)).

This follows by writing the window as (t,t+J] and intersecting the two allowed half-open integer ranges for t.
