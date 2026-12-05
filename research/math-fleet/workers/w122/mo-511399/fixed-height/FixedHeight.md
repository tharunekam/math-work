# Fixed integral heights in every normalized coefficient family

Fix a positive integer coefficient $a$, a positive integral input $t$, and a positive rational $P/Q$. Consider all models for which the three distinct positive integral coefficients satisfy

$$P^2(1+ct)=Q^2(1+at)(1+bt).$$

Every marked model at $t$ belongs to such a family, because one may take $P/Q=(1+at)(1+bt)/y_t$. For fixed parameters the quantity

$$\lambda=(Q/P)^2(1+at)>0$$

is constant, and $c+1/t=\lambda(b+1/t)$. Because $b\ne c$, we have $\lambda\ne1$.

**Theorem.** Given a finite positive integer bound $H$, only finitely many models in this family can have three distinct nonanchor marked inputs at most $H$. When the set of possible nonanchor inputs contains no pair $u,v$ satisfying the ratio relation below, only finitely many models can have two such inputs. In particular, in any infinite sequence of distinct six-mark models with fixed $a,t,P/Q$, at least three of the six marked heights eventually exceed any given bound.

**Proof.** Write $z=b+1/t$ and $k_x=1/t-1/x$ for every nonanchor positive integer $x$. Apart from its nonzero factor $(1+ax)x^2$, the ordinate-squared polynomial in the integral parameter $b$ at $x$ is

$$(z-k_x)(\lambda z-k_x).$$

Its two roots are distinct because $k_x\ne0$ and $\lambda\ne1$. Distinct $u,v$ yield distinct $k_u,k_v$. The two unordered branch pairs overlap precisely when

$$k_v=\lambda k_u\quad\hbox{or}\quad k_u=\lambda k_v.$$

If no overlap occurs, the product of the two ordinate-squared polynomials has four distinct roots. Its double cover of the projective line has four simple branch points and genus one. Every model marked at both inputs gives an integral $b$ and an integral product of ordinates. Clearing fixed rational denominators by a square if necessary gives an affine integral-point problem. Siegel's theorem then leaves only finitely many integral $b$.

Three distinct $k$ values cannot satisfy the pair-overlap condition for all three pairs. Opposite signs make a pair disjoint immediately. Otherwise replace their values by absolute values, put $q=\max(\lambda,1/\lambda)>1$, and order the magnitudes $e<f<g$. Pairwise overlap would force $f=qe$ and $g=qe$, a contradiction. Thus any three extra fixed inputs contain a pair giving a genus-one quartic; only finitely many models can realize them all. The finite union over triples of heights at most $H$ proves the first claim. The same argument over pairs proves the stronger conclusion when no ratio edge occurs.

This argument uses Siegel's theorem and yields no effective count of exceptional coefficients. An elementary specialization with an explicit infinite Pell ray and one discovered third mark appears in `Finiteness.md`. The formalizations cover rational factorization and the no-triangle obstruction. The application of Siegel and the genus calculation are supplied in the proof here.

Reference: Serge Lang, [*Fundamentals of Diophantine Geometry*, “Siegel's Theorem and Integral Points”](https://doi.org/10.1007/978-1-4757-1810-2_8).
