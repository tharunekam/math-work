# Bohr recurrence of fixed integer defects with macroscopic four-row matchings

Take a sequence of cubic integer $B_3$ clouds $E_j$ as in [FixedDefectGapMatrices.md](FixedDefectGapMatrices.md). Let $B_{j,1},\dots,B_{j,h}$ be any fixed finite list of subsets of their true unordered triple sums, each of cardinality at least $\theta L_j$, $\theta>0$. After passing to a subsequence there exist a Bohr neighborhood $P$ of zero in $\mathbb Z$, a set $Z$ of zero upper Banach density, and constants $\sigma,\rho>0$ such that **every fixed nonzero $d\in P\setminus Z$** has the following property along that common subsequence:

For all sufficiently late $j$, simultaneously for every color $\ell$, there are at least $\rho n_j^3$ pairs of triple sums $s,s+d$ both in $B_{j,\ell}$ whose six representing old vertices are pairwise separated by at least $\sigma L_j$. Here $\rho,\sigma$ are independent of $d$, and the onset may depend on $d$. Consequently at a positive fraction of old ordered endpoint pairs $(u,v)$, the exact shift $u-v+d$ has a linear-size matching of proper four-vertex rows with all the physical separations from those endpoints. This conclusion holds for each color. When a color specifies the rank or physical blocks of each vertex of the representing triple, the two endpoints and remaining four inputs may be assigned the corresponding roles.

The positive-correlation source is the classical spectral mechanism for Følner's theorem on difference sets, which gives a Bohr neighborhood up to a set of zero upper Banach density. See [*Stable functions and Følner's theorem*, Proceedings of the AMS](https://doi.org/10.1090/proc/17317). The transfer here uses the exact fixed-shift error estimate for close integer vertices.

## A single stationary collection of sum indicators

Place the vector of color indicators on the integer lattice. Choose an integer center uniformly in $[3t_j,3t_j+3L_j]\cap\mathbb Z$ and view the vector indicators at every integer offset from that center. Along a subsequence the resulting probability laws converge on the compact metrizable shift space over the finite alphabet $\{0,1\}^h$. The limit is shift-invariant because changing the center by a fixed offset has boundary cost $O(1/L_j)$. Write $T$ for its shift and $f_\ell$ for the coordinate-$\ell$ indicator at zero. Its mean is at least $\theta/4$ for large $j$ and in the limit. For every fixed $d$ the limiting overlap proportion of the two $\ell$ indicators is $Q_\ell(d)=\langle f_\ell,f_\ell\circ T^d\rangle$.

The spectral measure of $f_\ell$ is finite and positive; its atom at the trivial character has mass at least $(\int f_\ell)^2$. Split it into atomic and continuous parts. Truncate the atomic part to finitely many frequencies with tail of total mass below a fixed small multiple of $\theta^2$. On a common Bohr neighborhood of zero for these finitely many frequencies, the real part of the atomic Fourier coefficient is at least $(\theta/4)^2$ minus three times that tolerance. Intersect these neighborhoods over the finite list of colors.

For a continuous finite measure $\nu$ on the circle, the squared Fourier coefficients have interval averages tending to zero uniformly in the initial integer:
\[
       \sup_b \frac1m\sum_{k=1}^m |\widehat\nu(b+k)|^2\longrightarrow0 .
\]
Indeed, expanding the square gives an integral against $\nu\otimes\nu$; away from the diagonal the magnitude of the averaged character kernel is at most $\min(1,2/(m|1-z\bar w|))$, independently of $b$. The diagonal has zero product mass. Dominated convergence proves the formula. Thus the continuous Fourier coefficient exceeds the chosen tolerance only on a set of zero upper Banach density. The finite union over colors still has this property. It follows that $Q_\ell(d)\gg_\theta1$ for all $\ell$ and every $d\in P\setminus Z$.

## Uniform control of close representing vertices at each nonzero offset

Fix any nonzero integer $d$. The number of ordered six-entry configurations with prescribed triple difference $d$ having some two original vertices within $r$ is at most
\[
                  90n_j^2\,\omega_j(r)+36 n_j^2,\qquad
         \omega_j(r)=\max_z|E_j\cap[z-r,z+r]|.
\]
For each of 15 close-position choices there are at most $n_j\omega_j(r)$ assignments. A remaining signed four-subtotal has at most $6n_j$ ordered presentations unless it has two plus signs, two minus signs and value zero. The exceptional case is possible only when the removed entries have opposite signs and difference equal to $d$ up to orientation. For any chosen oriented position pair this fixes at most one ordered pair by $B_2$, since $d\ne0$. Its zero four-subtotal has at most $4n_j^2$ presentations and there are nine opposite-sign position pairs. The estimate is uniform over all nonzero $d$.

The lower bound on $Q_\ell(d)$ supplies $\gg_\theta L_j$ pairs of actual integer sums (each with its unique unordered triple), for every sufficiently large $j$ at this fixed $d$. Since $L_j\gg n_j^3$ by triple packing and $\omega_j(r)\le4r^{1/3}$ for integer $r\ge1$, take $r=\lfloor2\sigma L_j\rfloor$ with sufficiently small $\sigma=\sigma(\theta,D)>0$. The preceding estimate costs less than half the guaranteed pairs, even after designating their corresponding orderings. This leaves the asserted uniform number of separated configurations. Designating a positive and negative endpoint converts the residual equation to a proper four-row of shift $u-v+d$. At most $2n_j$ ordered four-rows occur for each fixed endpoint pair; at least a positive fraction of endpoint pairs consequently carry $\gg n_j$ rows each. Each vertex occurs in at most two unordered rows for this shift, so a greedy matching keeps a constant fraction.

Any fixed finite set of integer multiples $d,2d,\ldots,kd$ can also be made to satisfy the individual conclusions simultaneously for a positive-density set of $d$: the intersection of the inverse-image Bohr neighborhoods is a Bohr neighborhood, while the inverse images of $Z$ under the finitely many nonzero dilations still have zero upper Banach density. This last statement supplies separate endpoint graphs at the different multiples. A shared endpoint matrix for a common localized set of offsets was established in the companion note.
