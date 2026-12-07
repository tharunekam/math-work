"""An integer cut bound for all regular C4-free host graphs, and a strict separation.

Let A be the adjacency matrix of a simple k-regular C4-free graph of order
N>0. The leave L joins distinct pairs with no common neighbor and is
r-regular, r=N-1-k(k-1). For every vertex set S of size m put b=|∂_L S|,
the number of leave edges with one endpoint in S. Write ρ=k m mod N.
W103 previously formalized the sharp integer cut bound for a regular
host in LeaveCutEnergy.lean, at math-work commit
b5edec9482d89d10e85eec5fe331bc15922c546c. The new construction below
shows strict separation from real positivity at each fixed Ramsey scale.
The inequality is recalled here to make the separation self-contained:
    N b >= (N-k²)m(N-m) + ρ(N-ρ).                           (1)
Indeed for h_v=|N_A(v)∩S| we have sum h=k m and
sum h²=k m+m(m-1)-2e_L(S)=m(m+k²-N)+b.
At fixed integer sum k m, a list of N integer entries minimizes the sum
of squares if its entries differ by at most one: shifting a unit from
an entry to one at least two smaller strictly reduces the sum. Hence
N sum h²-(sum h)²>=ρ(N-ρ), proving (1). The bound without the last term
also follows from λ₂(L)≤k−1, or positivity of (k−1)I+J−L.
At N>k² the real bound alone already implies L is connected.

The same integer test also covers arbitrary original degree classes.
Put t=sum_{v in S}deg_A(v), w=sum_{v in S}deg_L(v), and ρ=t mod N.
Now sum h=t and sum h²=t+m(m-1)-w+b, by the same covered-pair count.
Thus N b >= t²-N[t+m(m-1)-w]+ρ(N-ρ), with no regularity assumption.

For every fixed real c>0, there are prescribed leaves on
N=k²+(2c+1)k+O(1) vertices with k tending to infinity which pass
the full real positivity condition and fail (1). These are candidates
excluded by a necessary condition. This does not assert that an order
admits no other leave, or establish the Ramsey theorem.

To see this, take k≡2 mod 4. Choose an odd positive integer s at distance
at most one from (2c+1)k/4. Set m=k²/4+s (even), N=4m, r=k−1+4s.
Use the additive group (Z/2)² × Z/m. In the zero group layer choose
(k−1+s)/2 distinct unordered pairs {z,−z}, excluding 0 and m/2, as the
internal generators. For each of the other three layers choose (s−1)/2
such pairs and the residue 0. All four choices are feasible for large
k. This makes a simple undirected Cayley graph of degree r. A single
layer S of size m has b=3sm. Since N−k²=4s, the real cut inequality
is an equality, but ρ=N/2 and its integral correction is positive.

Choose the four sets of pairs independently, uniformly within each
layer. The three nontrivial characters constant on Z/m have eigenvalue
(k−1+s)−s=k−1. For any nontrivial character χ of Z/m the population
values χ(z)+χ(−z) are real and in [−2,2]. Their sum over all (m−2)/2
available pairs is −1−χ(m/2), of absolute value at most two. Thus
for n sampled pairs the absolute mean of their sum is at most
4n/(m−2). For n>0 Hoeffding's sampling-without-replacement inequality
bounds the probability of deviation at least y by 2 exp(−y²/(8n)).
Use y=(k−1)/8 and take the union bound over the 4(m−1) choices of layer
and nontrivial χ. Since every n=O_c(k) and m=O_c(k²), the failure
probability tends to zero. On a successful choice, every eigenvalue
involving a nontrivial χ has absolute value at most
4y+3+4[(k−1+s)/2+3(s−1)/2]/(m−2)<k−1 for large k.
The three other nonconstant eigenvalues equal k−1, so the graph is
connected and λ₂=k−1. The proposed square (k−1)I+J−L has constant
eigenvalue k² and all other eigenvalues nonnegative. The construction
therefore passes positivity while its equitable four-part cut rules
out every host. Hoeffding, 1963, Theorems 2 and 4:
https://doi.org/10.1080/01621459.1963.10500830

Exact 40-vertex witness, requiring no random choices: take the Cartesian
product of K4 and the complement of the Petersen graph. Their degrees
are 3 and 6. The k=6, N=40 candidate leave has λ₂=5, and any of the
four Petersen-complement layers has b=30. Equation (1) requires b>=40.
The example below constructs the Petersen graph as the disjointness
graph of two-element subsets of a five-element set. Its spectrum and the
product spectrum are checked by exact characteristic polynomials.
"""

from itertools import combinations
import json
import sympy as sp


def audit():
    vertices = list(combinations(range(5), 2))
    petersen = sp.Matrix(10, 10, lambda i, j: int(set(vertices[i]).isdisjoint(vertices[j])))
    internal = sp.ones(10) - sp.eye(10) - petersen
    four = sp.ones(4) - sp.eye(4)
    x = sp.symbols("x")
    assert sp.Poly(internal.charpoly(x).as_expr(), x) == sp.Poly(
        (x - 6)*(x - 1)**4*(x + 2)**5, x)
    assert sp.Poly(four.charpoly(x).as_expr(), x) == sp.Poly((x - 3)*(x + 1)**3, x)
    leave = sp.kronecker_product(sp.eye(4), internal) + sp.kronecker_product(four, sp.eye(10))
    spectrum = sorted(i + j for i in [6] + [1]*4 + [-2]*5 for j in [3, -1, -1, -1])
    assert spectrum[-2:] == [5, 9]
    k, n, m = 6, leave.rows, 10
    assert all(sum(leave.row(i)) == n - 1 - k*(k-1) for i in range(n))
    cut = sum(leave[i, j] for i in range(m) for j in range(m, n))
    rho = k*m % n
    real_lower = (n - k*k)*m*(n-m)
    integer_lower = real_lower + rho*(n-rho)
    assert (n*cut, real_lower, integer_lower) == (1200, 1200, 1600)
    return dict(k=k, n=n, leave_degree=spectrum[-1], second_eigenvalue=spectrum[-2],
                cut=int(cut), required_cut=integer_lower//n, remainder=rho)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python optimization")
    print(json.dumps(audit(), indent=2))
