# Simultaneous modular distribution of one through six signed summands

This gives a common inequality for the cross-scale signed-triple estimates obtained in the December 7 scheduled worker run and extends the pointwise estimate through six summands. Fix any ordinary B₃ row of distinct naturals and $b_i=\lfloor\alpha a_i\rfloor$. Use almost every slope in a fixed bounded interval contained in $(3,\infty)$, as in [RoundedDilation.lean](RoundedDilation.lean). All statements below then hold simultaneously on the same transformed B₃ row.

For $1\le k\le6$, choose rank intervals $I_j\subseteq[1,N_j]$, signs $\sigma_j\in\{-1,1\}$, and let $P=\prod_j N_j$, $M=\prod_j |I_j|$, $N=\max(2,N_1,\ldots,N_k)$. For $q\ge1$ define
$$
 R(r)=\#\{(i_1,\ldots,i_k)\in\textstyle\prod I_j:
            \sum_j\sigma_j b_{i_j}\equiv r\pmod q\}.
$$
These are ordered records, with unrestricted choice of one site per prescribed interval. Write $b(k)=k+k(k+3)/6$. Uniformly for $1\le q\le N^3$,
$$
 \max_r |R(r)-M/q|
 \ll_\alpha \sqrt P\, q^{k/6}(\log(2N))^{b(k)}.                    \tag{1}
$$
For $1\le k\le3$ one also has
$$
 \left(\sum_{r\bmod q}|R(r)-M/q|^2\right)^{1/2}
 \ll_\alpha \sqrt P\, q^{k/6}(\log(2N))^{b(k)}.                    \tag{2}
$$
For these three orders (2) implies (1), with a stronger measure of the discrepancy. For intervals with $|I_j|\ge cN_j$ at every slot, (1) gives relative uniformity in every cell whenever $q^{1+k/6}(\log(2N))^{b(k)}=o(\sqrt P)$. The relative root-mean-square error tends to zero under the weaker condition $q^{(1+k/3)/2}(\log(2N))^{b(k)}=o(\sqrt P)$ whenever (2) applies. Thus the pointwise power of $P$ is $3/(6+k)$ and the mean-square power is $3/(3+k)$ in their respective ranges, with logarithmic slack at the endpoint.

For three summands, all comparable-sized moving intervals within their respective rank scales admit pointwise distribution through $P^{1/3}/(\log(2N))^5$ and mean-square distribution through $\sqrt P/(\log(2N))^7$. For two summands the respective powers are $3/8$ and $3/5$. For one summand, mean-square distribution reaches $N^{3/4}/(\log(2N))^4$. Here powers describe sufficient estimates. If the rank intervals are pairwise disjoint and $k\le3$, the integer signed records themselves are distinct: move negative terms across an equality, pad to triples if needed, and use ordinary B₃. The distinct role of each site recovers its original coordinate. This lets (1) and (2) count actual integer labels in this case.

## Fourier moments for rounded characters

For $0<|\theta|\le1/2$, $L\le 2N$ and dyadic $N$, one has
$$
 \left\|\max_{J\text{ interval}\subseteq[1,L]}
       \left|\sum_{i\in J}e(\theta\lfloor\alpha a_i\rfloor)\right|\right\|_6
 \ll \sqrt L\,\big(\log(2N)+|\theta|^{-1/6}\big).                \tag{3}
$$
Norms are over the slope interval. In the dyadic maximal argument from the base proof, replacing $k/q$ by any nonzero real frequency $c$ gives $\ll\sqrt L(1+1/|c|)^{1/6}$ for $\sum_{i\in J}e(c\alpha a_i)$, including the maximum over arbitrary intervals by subtracting two prefixes.

To verify (3), use $e(\theta\lfloor x\rfloor)=e(\theta x)e(-\theta\{x\})$. Smooth the periodic last factor by leaving it unchanged on $[0,1-1/H]$ and interpolating linearly to its value $1$ at $1$, with $H=4N$. The smoothed factor has bounded total variation and a derivative of total variation $O(H)$, uniformly in $\theta$. Integration by parts yields Fourier coefficients $O(\min(1,1/|t|,H/t^2))$ for nonzero integer $t$, with bounded constant coefficient. For $t\ne0$, $|t+\theta|\ge |t|/2$; these terms thus contribute $O(\sqrt L\log(2H))$. The constant Fourier coefficient contributes $O(\sqrt L(1+1/|\theta|)^{1/6})$. The replacement error is at most twice the count of sites in the terminal interval of length $1/H$ for $\{\alpha a_i\}$. Majorize it by its enlargement by $1/(8H)$ at each end convolved with the normalized interval kernel of that radius. Its constant contribution is $O(L/H)$; the sum of absolute values of its other coefficients is $O(1)$, by the bound $C\min(1/H,1/|t|)\min(1,H/|t|)$. Their nonzero integer frequencies cost $O(\sqrt L)$ including the interval maximum. This proves (3).

## Products, Parseval, and simultaneous moduli

For $1\le u<q$ put $d(u)=\min(u,q-u)$ and $V_u=\log(2N)+(q/d(u))^{1/6}$. The product of the signed Fourier sums over the $k$ intervals has $L^{6/k}$ norm $\ll \sqrt P\,V_u^k$ by Hölder and (3), including the supremum over all the intervals. This argument uses no independence of their ranks or phases. For every $1\le m\le6$,
$$
 q^{-1}\sum_{u=1}^{q-1} V_u^m\ll (\log(2N))^m
$$
when $q\le N^3$. For $m<6$ the average of the power of $q/d(u)$ is bounded, and for $m=6$ its extra $O(\log(2q))$ fits the displayed bound. Fourier inversion on the residue group, with its constant term removed, and Minkowski give an $L^{6/k}$ norm $\ll\sqrt P(\log(2N))^k$ for the maximum cell discrepancy at fixed $q$. This is where the upper limit $k=6$ is used.

For $k\le3$ cyclic Parseval expresses the sum of squared cell discrepancies as $q^{-1}\sum_{u\ne0}$ of the squared product magnitudes. The $L^{3/k}$ norm of this nonnegative expression, including the supremum over interval choices as an upper bound inside the sum, is $\ll P(\log(2N))^{2k}$. Taking the square root gives the same $L^{6/k}$ estimate as for the maximum cell.

Take dyadic $N=2^v$ and bin the endpoint scales $N_j$ dyadically; bounding them from above by the bin endpoints increases $P$ by at most $2^k$. For each choice of bins and each dyadic modulus group $Q\le q<2Q$, at most $Q$ moduli contribute to Markov's inequality. At threshold $\sqrt P Q^{k/6}(\log(2N))^{b(k)}$ the exceptional probability is $O((v+1)^{-k-3})$. There are $O((v+1)^{k+1})$ choices of the endpoint bins and the modulus group up to $N^3$. Summing over dyadic $N$, the finitely many signs and orders, and applying Borel–Cantelli proves both estimates. The case $q=1$ is exact.

The [exact finite verifier](verify_rounded_mixed_moments.py) tested 3,402 signed convolution and cyclic Parseval cases, 24,570 modular inversion identities, and 42 disjoint integer-label injectivity cases on three rounded ordinary B₃ rows through six summands. These checks concern the finite identities. The metric estimates are proved above mathematically.
