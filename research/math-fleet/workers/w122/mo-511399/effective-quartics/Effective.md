# Effective classification at two extra heights, without imposing a coefficient cap

In the normalized family of `../fixed-height/FixedHeight.md`, write $n=P^2$, $m=Q^2(1+at)$, so $ntc=mtb+m-n$. For any positive input $x$ use the integral quadratic

$$G_x(b)=(1+ax)(1+bx)\big(nt+(m-n)x+mtbx\big)=nt F_x(b).$$

Fix distinct nonanchor inputs $u,v$ with disjoint branch pairs. If $1+au$ and $1+av$ have equal squarefree parts, then $G_uG_v$ has square leading coefficient $(mtuv)^2(1+au)(1+av)$. We obtain an effective coefficient bound using only elementary arithmetic. This applies to every tuple in this subcase.

Write the quartic as $f(b)=s^2b^4+Jb^3+Kb^2+Lb+M$. Let $H(b)=h_2b^2+h_1b+h_0$, with $h_2=8s^4$, $h_1=4s^2J$, $h_0=4s^2K-J^2$. The identity

$$64s^6f(b)-H(b)^2=R_1b+R_0$$

has $R_1=64s^6L-2h_0h_1$ and $R_0=64s^6M-h_0^2$. They cannot both vanish on a quartic with distinct roots. Beyond the integer cutoff

$$2+\max\left(\left\lfloor{2(|h_1|+|h_0|)\over h_2}\right\rfloor,\ \left\lfloor{|R_1|+|R_0|+1\over h_2}\right\rfloor\right),$$

we have $H(b)>h_2b^2/2$ and $|R_1b+R_0|<h_2b^2-1$. If $f(b)$ is a square, the integer square $(8s^3\sqrt{f(b)})^2$ then lies strictly between $(H(b)-1)^2$ and $(H(b)+1)^2$. It must equal $H(b)^2$. This leaves just one possible additional coefficient, the positive integral root of $R_1b+R_0$ if it exists. `QuarticExclusion.lean` checks the polynomial identity and the integer square gap.

For $b$ through the cutoff, the search enumerates the first quadratic's generalized Pell equation, so it avoids iterating billions of coefficients. With $z=bu$, $M'=nt+(m-n)u$, $N=mt$, $k=\mathrm{sqfree}(nt(1+au))$, the necessary equation is

$$(2Nz+M'+N)^2-4NkW^2=(M'-N)^2.$$

Here $M'-N=(m-n)(u-t)\ne0$. Each recovered $b$ is checked for integrality of $c$, positivity, distinct coefficients, and exact integer ordinates at $t,u,v$. The finite result covers arbitrary positive coefficients $b,c$ for those prescribed parameters and heights. Pairs with intersecting branch sets are excluded from the quartic count.

For $a\le4,t\le5,P,Q\le2,x\le48$, the 60 pencils yielded 1,245 disjoint quartics and one intersecting pair. There was exactly one pertinent coefficient model, $(4,39,511)$, with $(x,y)=(1,320),(3,1534),(31,48950)$. Direct inspection of $1\le b\le600$ recovered the same members in that box. An independent complete search in $x\le10^{100}$ found exactly these three marks on the recovered curve. The maximal coefficient cutoff derived among the 1,245 quartics was $1207141564129371750328020002$.

To replay with SymPy, place `square-anchor-projection/pell_fibers.py` on `PYTHONPATH`. Run `python effective_quad.py 4 5 2 2 48 600 out.jsonl`. The sixth numeric argument is the upper bound of the optional direct cross-check; the Pell search always covers all positive coefficients.

The replay first eliminates pencils with no integral $c$. The exact obstruction is $t\nmid(m-n)$ or, after division by $t$, $\gcd(m,n)\nmid(m-n)/t$. In the control these conditions exclude 523 quartics in 24 pencils before the square-gap calculation. The largest bound after this shortcut is $44917017523814899517532194$. The retained model is identical to the run that computed all 1,245 quartic bounds.
