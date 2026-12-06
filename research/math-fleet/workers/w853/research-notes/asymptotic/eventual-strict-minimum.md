# Eventual strict minimization of the Toeplitz distance permanent

Let $D^{(n)}_{ij}=|i-j|$ for $1\le i,j\le n$. There is an absolute integer $N$ such that for every $n\ge N$ and every nonidentity permutation $f$ of $1,\ldots,n-1$, extended by $f(0)=0$,
\[
  \operatorname{per}\big(f(|i-j|)\big)>\operatorname{per}D^{(n)} .
\]
This is an asymptotic result. No numerical value of $N$ is asserted. The registered A085807 claim includes every finite order, so a finite gap remains.

The proof uses these W853 notes, each with independent mathematical content:
* Discrete rearrangement and capacity: 11dcecd14f09ce367a9da4f6e8fcc55aea772433.
* Finite mean-square restriction for the actual permanent: 24841e113e05d75ab76de6ba4c3bafdca050aaf8.
* Stability of the scaled matrices and determinant factors: fedac4a04cc7c862ced3487a397c047add399e37.
* Rook-polynomial expansion with uniform complex remainder: 9b8bd28d1803d6a85e042fb32cd0edc68d2f35dd.

## Reduction to a small displacement

Suppose there are arbitrarily large counterexamples to the stated strict inequality and select a sequence of them. Write $A_{ij}=f(|i-j|)$, $\delta_d=f(d)-d$ and $L=\sum\delta_d^2$. Every nonidentity permutation has $L\ge2$. Along this sequence the finite comparison gives $L\le68n^2$. Let $S_0,S_1$ be the symmetric doubly stochastic scalings of $D,A$, put $E_i=S_i-J$, and write $H=E_1-E_0$. We have, with absolute constants,
\[
 \|H\|_F=O(\sqrt L/n^{3/2}),\quad
 \|H\|_{\rm max}=O(\sqrt L/n^2),\quad
 \|H\|_*\le\sqrt n\|H\|_F=O(\sqrt L/n).
\]
The function $\Psi(E)=-\frac12\log\det(I-E^2)$ satisfies
$|\Psi(E_1)-\Psi(E_0)|=O(L/n^3)$. Both matrices have maximum entry $O(1/n)$, operator norm bounded by a fixed $q<1$, and bounded nuclear norm: $E_0$ is negative semidefinite with trace $-1$, and $\|H\|_*=O(1)$. For real scalings the log permanent decomposes exactly as the sum of the log capacity and the log permanent of the scaling. The normalized-permanent expansion in the companion note in particular gives $\log p(E_i)=\Psi(E_i)+O(1/n)$, where $p(E)=n^n\operatorname{per}(J+E)/n!$. The quantitative capacity gap is at least $3L/(64n^2)$ on the log scale. Hence
\[
 0\ge\log{\operatorname{per}A\over\operatorname{per}D}
   \ge {3L\over64n^2}-O(L/n^3+1/n).
\]
For all sufficiently large $n$ this implies $L=O(n)$ on the selected sequence.

## Variation of the explicit finite-size correction

Recall, for the matrix $\Omega=\bigl(\begin{smallmatrix}0&E\\E&0\end{smallmatrix}\bigr)$, the definitions $\Gamma=\Omega(I+\Omega)^{-1}$, $g_i=\Gamma_{ii}$, $d_E(t)=\det(I-t^2E^2)^{-1/2}$, and
\[
 V(E)=-\tfrac34\sum g_i^2
 +\tfrac1{18}\sum_{i\ne j}(9g_i g_j\Gamma_{ij}+6\Gamma_{ij}^3)
 +{d_E''(1)\over2n d_E(1)} .
\]
For the two endpoints one has
\[
                |V(E_1)-V(E_0)|=O(\|H\|_F/n).
\]
Here are details. Resolvent identities give $\|\Delta\Gamma\|_F=O(\|H\|_F)$, where $\Delta$ denotes the endpoint difference. The diagonal blocks of $\Gamma$ equal $-E^2(I-E^2)^{-1}$. Their differences have nuclear norm $O(\|H\|_F)$ because $\|E_1^2-E_0^2\|_*\le(\|E_1\|_F+\|E_0\|_F)\|H\|_F$. Hence $\|\Delta g\|_1=O(\|H\|_F)$ by the trace-norm bound on the sum of absolute diagonal entries. At both endpoints $\|\Gamma\|_{\rm max}=O(1/n)$, $\|\Gamma\|_F=O(1)$, $\|g\|_\infty=O(1/n)$, and $\|g\|_1=O(1)$.

For the squared diagonal sum use $\|\Delta g\|_1$ and $\|g\|_\infty$. For the cubic entry sum use Cauchy--Schwarz and bound the Euclidean norm of the array $(\Gamma_{ij}^2)_{ij}$ by $\|\Gamma\|_{\rm max}\|\Gamma\|_F$. For the term $g^{\mathsf T}\Gamma g$, variation of either exterior vector costs $O(\|\Delta g\|_1/n)$, since $\|\Gamma g\|_\infty=O(1/n)$. Variation of the middle matrix costs $O(\|\Delta\Gamma\|_{\rm op}/n)$ since $\|g\|_2=O(n^{-1/2})$. Removing the diagonal terms only subtracts sums of cubes $g_i^3$, with the same bounds. Finally $\log d_E(t)=\frac12\sum_{k\ge1}t^{2k}\operatorname{tr}((E^2)^k)/k$. On a fixed complex neighborhood of 1 its endpoint difference is $O(\|H\|_F)$ by the nuclear-norm bound for $\Delta(E^2)$ and the spectral gap. Its first two derivatives obey the same estimate by Cauchy's formula, and are individually bounded. This proves the assertion for $d_E''/d_E$ and finishes the bound on $V$.

## Variation of the analytic remainder

Use the complex line $E(z)=E_0+zH$ for $|z|\le R=n/\sqrt L$. Since $L=O(n)$, $R$ tends to infinity. On the whole disk, $E(z)$ is symmetric and has zero row and column sums. The bounds above give
\[
 \|E(z)\|_{\rm max}=O(1/n),\quad
 \|E(z)\|_*=O(1),\quad
 \|E(z)\|_{\rm op}\le\|E_0\|_{\rm op}+R\|H\|_F
               \le q+O(n^{-1/2})<q'<1
\]
for a fixed $q'$ at all sufficiently large $n$. The companion expansion holds uniformly there:
$p(E(z))/d_{E(z)}(1)=1+V(E(z))+O(n^{-2})$, where $V(E(z))=O(1/n)$. For large $n$ this quotient lies in a fixed disk about 1 excluding zero. Its log branch near 1 therefore defines a holomorphic function
\[
 T(z)=\log\!\left({p(E(z))\over d_{E(z)}(1)}\right)-V(E(z)),
 \qquad\sup_{|z|\le R}|T(z)|=O(n^{-2}).
\]
Cauchy's estimate, for example on disks of radius $R/2$ around each point of $[0,1]$, gives
\[
            |T(1)-T(0)|=O(n^{-2}/R)=O(\sqrt L/n^3).
\]

Combining the determinant estimate with the endpoint and analytic variation bounds yields
\[
 \log{\operatorname{per}A\over\operatorname{per}D}
 \ \ge\ {3L\over64n^2}
  -O\!\left({L\over n^3}+{\sqrt L\over n^{5/2}}
                  +{\sqrt L\over n^3}\right).
\]
The constants are uniform along every selected sequence above. Because $L\ge2$, each error divided by $L/n^2$ tends to zero. The log ratio is therefore positive for all sufficiently large orders on this hypothetical sequence. This contradicts its definition and proves eventual strict minimization.

## Remaining finite scope

This argument does not supply a practical cutoff or a complete check below it. Known finite checks and the separately proved band families retain their stated scope. In particular this is not a complete solution of the registered all-orders root. The positive-congruence component in its canonical reduction has a different, existing proof. The Gaussian expansion methodology is credited in the companion manuscript and in Divoux and Wang, https://arxiv.org/pdf/2610.23755v1 .
