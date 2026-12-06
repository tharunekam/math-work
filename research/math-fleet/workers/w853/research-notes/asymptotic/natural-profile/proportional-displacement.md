# Whole band permutations with maximum displacement proportional to the path order

For a permutation \(f\) of \(1,\ldots,n-1\), write \(K(f)=\max_d|f(d)-d|\). The permanent of \(A_f=(f(|i-j|))\), with diagonal zero, is strictly larger than the permanent of the natural path \(D\) for every nonidentity \(f\) in the following ranges.

| Order \(n\) at least | Sufficient bound on \(K(f)\) |
| ---: | ---: |
| 1000 | \(n/320\) |
| 2000 | \(n/210\) |
| 5000 | \(n/165\) |
| 10000 | \(n/152\) |
| 12000 | \(n/150\) |

No constraint is imposed on the locations of the changed bands, the number of changed bands, their cycles, or the number of inversions. In fact throughout the convex hull of these band permutations the sums of cofactors along the positive diagonals strictly decrease with distance. Thus any nonconstant motion along a line segment in this hull with nonnegative prefix sums of band-weight increments strictly raises the permanent. The proof uses the five independently certified W853 natural scaling bounds for every \(n\ge1000\). It leaves permutations outside the stated displacement windows open at the orders not covered by other arguments.

## Setup and scaled cofactor sizes

Retain \(l=43/40,\ m=64/25,\ v=207/50,\ b_0=89/50,\ \kappa=19/50\), and the natural scale \(a_i=nu_i\) and \(B^0_{ij}=a_i a_j |i-j|/n\) of scaled-adjacent-exchange.md (ad0e3bbbddb7450e94b689232674e43691e3f18a). Thus \(l\le a_i\le m,\ n|\Delta a_i|\le v,\ \max B^0\le b_0\), each row sum is \(n\), and the minimum raw overlap of two rows is at least \(n\kappa\). The mean of \(a\) is at most \(T=2n/((n-1)l)\), its mean square at most \(V=(m+l)T-ml\). The profile is symmetric, unimodal, and has total variation at most \(2m\) after zero extension. Set \(H=m^2+mv\).

Fix \(K\) as the maximum allowed integer displacement and \(x=K/n\). A point of the stated convex hull has band weights \(d+e_d\), \(e_0=0,\ |e_d|\le K\). Write \(P_j=\sum_{d\le j}e_d\). For a single permutation, \(0\le P_j\le K^2\): the extras and omissions relative to \([1,j]\) lie in the next and previous \(K\) labels respectively. With \(s\) extras the largest possible excess is \(s(2K-s)\le K^2\). These bounds pass to convex combinations, as does \(P_{n-1}=0\). Normalize by \(A_{ij}=(|i-j|+e_{|i-j|})/n\) and set \(B=\mathrm{diag}(a)A\mathrm{diag}(a)\).

The scaled row sums \(n+h_j\) satisfy \(|h_j|\le n\eta,\ \eta=2m^2x^2\). In fact \(h_j=(a_j/n)\sum_d e_d(a_{j-d}+a_{j+d})\), with \(a\) zero outside the sites. Summation by parts against \(0\le P_d\le K^2\) uses distinct edges from the total variation of \(a\) in the two directions. Also \(B_{ij}\le b=b_0+m^2x\), and the absolute perturbation sum in any column is at most \(n x mT\).

Let \(G_r\) bound the ratio of two positive scaled permanents differing in one deleted index at codimension \(r\). For all \(r\le n/15\) one may take 100. To see this use two-edge insertion into a size \(s=n-r\) minor of \(A\) as in scaled-adjacent-exchange.md. Convex combinations here have entries at most 1. The \(h\)-th smallest entry in a retained row/column is at least \((h-2-2K)_+/(2n)\), because an unperturbed path row has at most two entries at each positive distance and entries changed by at most \(K/n\). Reversed rearrangement of the \(s-1\) insertion products gives at least \(I=w(w^2-1)/(24n^2)\), \(w=s-4K-4\), times the child matching weight. The child and chosen insertion site are recoverable. Therefore a one-index replacement costs at most the factor \((m/l)(1+n/I)\) after scaling. For \(x\le1/150,\ n\ge1000,\ r\le n/15\) this is below 100.

The overlap recursion of the single-coordinate proof now reads
\[
 G_r-1\le\alpha_r+\beta_r(G_{r+1}-1),\quad
 \alpha_r=\frac{2\eta+rb/n}{1-\eta-rb/n},\quad
 \beta_r=\frac{1-\kappa+\eta+2xmT+rb/n}{1-\eta-rb/n}.
\]
Indeed the remaining row sums are between \(n(1-\eta)-rb\) and \(n(1+\eta)\), while the common raw mass on surviving columns is at least \(n\kappa-2nxmT-rb\). An exchanged row expansion uses the same child weights, whose excess over their normalized minimum is at most \(G_{r+1}-1\). Transposition gives the same for columns.

In particular \(G_r\le12\) for \(r\le\lfloor n/30\rfloor\). The checker evaluates common upper bounds \(\alpha,\beta\) at \(r/n=1/15,\ n=1000,\ x=1/150\). There are at least 32 recursion steps between \(\lfloor n/15\rfloor\) and \(\lfloor n/30\rfloor\); the bound follows from \(\alpha/(1-\beta)+99\beta^{32}\le11\) and \(\alpha+11\beta\le11\).

## A recurrence for moving one deleted index by one site

Let \(L_r/n\) be an upper bound for \(|C-C'|/\min(C,C')\) when the two permanents of \(B\) at codimension \(r\) exchange one deleted column for its adjacent site. By transposition it also bounds adjacent deleted rows. Expand the two permanents along the exchanged columns \(j,j+1\), with common positive child weights \(w_k\in[1,g]\) on the \(n-r\) surviving rows \(I\), where \(g=G_{r+1}\) after normalization. Either expanded permanent is at least \(n(1-\eta)-rb\).

The difference coming from the natural columns has absolute value at most
\[
 (g+1)rH/(2n)+(g-1)mT .
\]
Indeed the full unweighted difference sums to zero, each of the \(r\) missing terms has magnitude at most \(H/n\), and the full absolute sum of the natural difference is at most \(2mT\). Center the surviving weights at \((g+1)/2\).

Extend \(E_z=e_{|z|}\) to negative indices and take it zero outside its original range. The remaining numerator splits as
\[
 \frac{a_{j+1}-a_j}{n}\sum_{k\in I}a_k E_{k-j}w_k+
 \frac{a_{j+1}}{n}\sum_{k\in\mathbb Z}(E_{k-j-1}-E_{k-j})\,a_k w_k\,1_{k\in I}.
\]
The first term is at most \(x v T g\). For the second, summation by parts bounds it by \(mx\) times the total variation of the zero-extended sequence \(a_k w_k 1_{k\in I}\). Deleting the \(r\) sites raises the total variation of \(a\) by at most \(2rm\). Consequently all scale variations and boundary or missing-site jumps contribute at most \(2m(r+1)g\). For neighboring surviving sites, the weights represent adjacent-index choices at depth \(r+1\), so \(|w_{k+1}-w_k|\le g L_{r+1}/n\). Their contributions after multiplication by \(a_k\) sum to at most \(Tg L_{r+1}\). This step controls arbitrary oscillation of the permuted band labels. We obtain
\[
 L_r\le
 \frac{(g+1)rH/(2n)+(g-1)mT+
    xg\{vT+2m^2(r+1)+mT L_{r+1}\}}{1-\eta-rb/n}.
\]

For every \(r\le r_0=\lfloor n/30\rfloor\), one may start with the rough bound \(L_r\le1000(r+1)\). At \(r_0\), \(G_{r_0}\le12\) gives \(L_{r_0}\le11n<330(r_0+1)\). Below that depth, substitute \(g\le12,\ L_{r+1}\le1000(r+2)\), \(r/n\le1/30,\ x\le1/150\) in the recurrence, divide by \(r+1\), and use \((r+2)/(r+1)\le3/2\) and \(1/(r+1)\le1/2\). The checker verifies that the result is below 1000. This argument is uniform even for arbitrarily large \(n\).

## The band inequality

Write \(c_{ij}\) for the scaled one-deletion permanents and \(z=\min c_{ij}\), so \(z\le c_{ij}\le G_1^2 z\). In units of the same positive scaling factor, the unscaled diagonal cofactor sum is \(F_d=\sum_{i<n-d}a_i a_{i+d}c_{i,i+d}\). Replacing adjacent cofactors by a common one incurs an error bounded by \(z G_1^2 V L_1\), since \(\sum_i a_i a_{i+d+1}\le nV\). As in the single-coordinate proof, the positive autocorrelation decrease of the symmetric unimodal \(a\) is at least \(a_0^2\), by decomposition into central intervals. Replacing the common cofactor by \(z\) costs at most \(z(G_1^2-1)m(m-l)\), since negative weight differences only occur on the increasing half. Thus
\[
 (F_d-F_{d+1})/z\ge l^2-(G_1^2-1)m(m-l)-G_1^2 V L_1 .
\]
The checker starts \(G_{65}=100\) and \(L_{16}=17000\), recurses at the five displayed worst-order corners, and rounds every rational bound upwards. Each corner has loss below 1.13 against the baseline 1.155625. Every input error decreases if the order rises or \(x\) falls. This proves \(F_d>F_{d+1}\) simultaneously for every \(d\).

Finally the directional derivative toward \(f\) from the identity along the straight segment is a positive fixed scaling factor times \(\sum_d(f(d)-d)F_d=\sum_{d=1}^{n-2}P_d(F_d-F_{d+1})\). A nonidentity permutation has at least one positive prefix excess. The same identity applies on any line segment in the stated convex hull if the direction has nonnegative prefix sums, at least one positive. Integration gives the asserted strict permanent comparison.
