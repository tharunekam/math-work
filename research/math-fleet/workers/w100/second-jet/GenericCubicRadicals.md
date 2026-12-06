# Generic unrestricted quartic kernels with a radical

Let \(E=U\oplus N\) be real Euclidean, and let \(C\) be a nonzero cubic supported on \(U\) with full support there. Put \(m=\dim N\). For every ordinary real coordinate orbit of the active cubic, a nonempty real Zariski-open set of active frames has
\[
 \ker Q_C=N^*\otimes\operatorname{Sym}^3N^* .
\]
Its dimension is \(m\binom{m+2}{3}\). This is the smallest possible kernel in this orbit.

If \(U\) is Hermitian and \(C\) is the real part of a full-support holomorphic cubic on \(U\), restrict instead to complex-linear changes of active frame. On a nonempty real Zariski-open subset of **each** such orbit the kernel consists of the same \(N^4\) tensors and one phase mode for each real normal covector. Its dimension is \(m\binom{m+2}{3}+m\). The first jet is unrestricted in both statements. In particular it need not preserve the given rank or any complex structure.

Write \(I\) for the quarter turn on \(U\). For \(\nu\in N^*\) the phase mode is defined by
\[
 J_n(u,v,w)=-\tfrac13\nu(n)\langle I C(u,v),w\rangle,\qquad
 J_a(n,u,v)=\nu(n)\langle C(Ia,u),v\rangle .
\]
Extend by symmetry in the three cubic inputs and set all other slot patterns to zero. The lowered \(I\) action can be transferred between cubic inputs. The anticommuting normal construction gives \(Q_C(J)=0\) for each such \(\nu\). Indeed the only possible equations have one normal lowered slot, and these are precisely its scalar and active-vector equations for \(M=I,D=-IC/3\). A nonzero active cubic makes the phase map in \(\nu\) injective. [Anticommuting normal calculation](AnticommutingNormal.md)

## The ordinary real flag

Use a general polar hyperplane \(H=\ker T(e,e,\cdot)\subset U\) with \(h(e)\ne0\) as in the full-support induction. It has essential restricted cubic \(r\). For a binary active cubic its polar map is dominant on the projective line since the two partials are independent. One can therefore also choose its polar line outside the finite zero locus of \(h\). For a ternary essential cubic the generic Hessian rank is three, since a cubic with identically vanishing Hessian in at most four variables is a cone. The general polar-section proof then applies inductively at every higher dimension. [Polar hyperplane lemma](PolarHyperplaneInduction.md) · [Gondim and Russo](https://arxiv.org/abs/1312.1618)

Start with an ordinary real cubic line. Its exact diagonal kernel is \(N^4\). Induct on the active dimension while retaining the same extra normal space \(N\). The rescaled family is
\[
 C(t)=C_0+t^2 C_2+t^3 r,\qquad C_0=a z^3,\quad C_2\sim zq(H,H).
\]
All \(N^4\) jets lie in the kernel for every \(t\). If the kernel over \(\mathbb R(t)\) were larger, subtract all \(N^4\) coefficients from a nontrivial remainder, clear denominators, and divide by the common \(t\)-power to get \(J(t)\) with \(J_0\ne0\). The \(N^4\) coordinates remain zero. As in the full-support proof \(J_0,J_1\) are supported in \((H\oplus N)^4\). Restrict all five slots of the order-three equation to \(H\oplus N\). The mixed order-two tensor sends two arguments of \(H\oplus N\) into the cubic line, so the equation reduces to \(Q_r(J_0)=0\) there. By induction \(J_0\) is an \(N^4\) jet, contradicting the normalization. The same argument works over the complexification of ordinary real forms for the polynomial-density step.

## The holomorphic real-part flag

Let \(A\) be the real harmonic plane corresponding to the chosen active complex line, let \(H\) be the realification of the complex polar hyperplane, and put \(R=H\oplus N\). The base case of one complex active dimension, with every \(m\), is the harmonic-block theorem. [Harmonic block with arbitrary radical](MixedCubicBlockRigidity.md)

If a kernel over \(\mathbb R(t)\) were larger than the asserted dimension, fix a linear complement to the known modes before taking its leading coefficient. First set the \(N^4\) coordinates to zero. For each normal basis vector subtract the ambient phase of \(C(t)\) to set one corresponding \(A^3N\) phase coordinate to zero. These chosen coordinates of the ambient phase are independent of \(t\), since restriction of \(C(t)\) to \(A^3\) is precisely \(C_0\). These normalizations remain true after clearing denominators and dividing out powers of \(t\). Take a nonzero \(J_0\).

The kernel of \(C_0\) gives \(J_0,J_1\) of type \(R^4\) plus the phase of \(A\) with a covector on \(R\). For the order-three equation, all slots in \(R\) give \(Q_r(J_{0,R^4})=0\). Induction makes this part an \(N^4\) jet plus the \(H^3N\) phase of \(r\) with some covector \(\nu\). The \(N^4\) part was normalized to zero. In the distinct sector \(A^3R^2\), the same eight-row harmonic calculation as in the full-support case gives \(r(\sigma,s,s)=0\) for all real \(s\in R\), where \(\sigma\in R\) represents the covector of the \(A\)-phase of \(J_0\). The cubic \(r\) has radical exactly \(N\), so \(\sigma\in N\). The prescribed \(A^3N\) coordinates kill this phase. Thus the only surviving candidate for \(J_0\) is the \(H^3N\) phase \(\nu\).

Now take the \(AH^3N\) part of the order-two equation \(Q_{C_0}(J_2)+Q_{C_2}(J_0)=0\). Any nonzero contraction of \(C_0\) has at least two free \(A\) slots and drops out. Evaluate the normal output against \(n\in N\) at the test vector \(a+u\), with \(a\in A,u\in H\), and retain the term linear in \(a\). The first original quartic term has normal output zero. The \(H\)-component of \(C_2(a+u,a+u)\) equals \(2C_2(a,u)\). The remaining two terms give
\[
 2\nu(n)\left[5r\big(I C_2(a,u),u,u\big)
              -4r\big(Iu,u,C_2(a,u)\big)\right]
  =2\nu(n)r\big(Iu,u,C_2(a,u)\big).
\]
The equality uses the symmetry of the holomorphic trilinear tensor and the transfer of \(I\) between its inputs.

If \(\nu\ne0\), the last expression vanishes for every \(a,u\). In complex coordinates with holomorphic product \(T\) for \(r\), the complex representative of \(C_2(a,u)\) is a nonzero real normalization times \(\bar a\,\bar Q\,\bar u\), where \(Q\) is the symmetric matrix of the quadratic term. Vary the complex scalar \(a\) to get both real and imaginary parts. Polarizing the complex variables \(u,\bar u\) independently yields
\[
 T(z,z)^t\bar Q w=0 \qquad\text{for all }z,w.
\]
The vectors \(T(z,z)\) span the active space \(H\) over \(\mathbb C\), so \(Q=0\). This is impossible for the chosen general \(e\). In the splitting \(\mathbb Ce\oplus\ker T(e,e,\cdot)\) its Hessian is block diagonal with a nonzero one-dimensional block and the tangent block \(Q\). Its general rank is at least two for an essential cubic with at least two variables, as its polar map is nonconstant. We may impose this open condition together with the essentiality of the section. Hence \(\nu=0\), contradicting \(J_0\ne0\).

The two cases supply an individual frame with minimal kernel. The nonvanishing minor condition gives the stated open dense sets since the displayed known modes give the corresponding uniform lower bounds on nullity. [Direct mixed coefficient verifier](verify-proper-radical-phase.mjs) · [48 exact output comparisons](proper-radical-phase-verification.json)

## Consequences for smooth fields

At an **actual** ordinary Euclidean value with the minimal kernel, every \(C^2\) quartic solution has \(DC=0\) at that point, including points where rank may change. Indeed \(J=DC\) lies in \(N^4\). Differentiate the original quartic in a direction \(w\in N\) and test on \(u\in N\). The term \(Q_C(D_wJ)(u)\) vanishes since \(C\) annihilates \(N\). Thus \(Q_{J_w}(J)(u)=0\) on \(N\) for all \(w,u\). The linear-field-zero theorem forces the whole restricted \(J\) to vanish. [Linear-field-zero theorem](LinearFieldZero.md)

There is a neighborhood conclusion under constant rank. On a constant-rank patch of ordinary cubic values, minimal quartic nullity persists near any value attaining it by openness of its nonzero minor and the dimension of the universal \(N^4\) kernel. The first derivative therefore lies in \(N(p)^4\) throughout that neighborhood. For smooth local sections \(n_j(p)\) of the radical, differentiating \(C(n_1,n_2,n_3)=0\) gives \(DC[v](n_1,n_2,n_3)=0\), since every term differentiating one section still has two radical inputs. Thus \(DC=0\) on the neighborhood. Connectedness gives global constancy on a connected constant-rank domain encountering such an actual value by the open-and-closed fiber argument. Pointwise genericity after a possible change of coordinates does not impose this condition on the metric of a given field.

The signed W100 fixed-vector reduction assumes smoothness and positive constant maximum in a single fixed Euclidean metric. Applying the ordinary constant-rank argument above to that reduction would additionally require proving that each required ball contains a constant-rank neighborhood meeting the minimal-kernel stratum. Establishing these visits remains open. The quartic identity comes from JD Jones's work on the Euclidean dual-midpoint conjecture of Frank Nielsen and Kazuki Okamura. The generic kernel classification is a mathematical proof awaiting Lean formalization. [Original conjecture](https://arxiv.org/abs/2609.07551)
