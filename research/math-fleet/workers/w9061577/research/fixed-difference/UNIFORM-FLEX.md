# An unconditional rational-flex obstruction for every fixed difference

Set $N=24\cdot 8782=210768$. For **every** integer $r$, write $A=6r^2-2$. The projective cubic over $\mathbb Q$ with affine equation
$$C_r:\quad 2j^3+z^3+Aj-z-N=0$$
has no rational flex. In particular, its hyperplane divisor cannot equal three times a rational point on this plane model. This result does not assert that $C_r$ has no rational point.

## Integral tangent slope

There is no rational point at infinity, since its only possible ratio would have cube $-2$. A finite rational point has $3z^2-1\ne 0$, since $1/3$ is not a rational square. Thus its tangent has a rational slope $t$. Restrict along $(j+h,z+th)$. The linear and quadratic coefficients must both vanish at a flex:
$$6j^2+A+(3z^2-1)t=0,\qquad 6j+3zt^2=0.$$
In particular $2j=-zt^2$. Substitution into the cubic and tangent gives
$$2N=(t^3+2)[z^3(t^3+1)-z],\qquad 2(t-A)=3z^2t(t^3+2).$$
Multiplying the first identity by $3t$ and substituting the second yields
$$zB=-6Nt,\qquad B=t^4+4t+2A(t^3+1).$$
Consequently
$$(t-A)B^2-54N^2t^3(t^3+2)=0.$$
This is a monic integer polynomial of degree nine in $t$, hence $t$ is an integer. Equivalently, for $t=m/d$ in lowest terms, multiplying by $d^9$ reduces to $m^9\equiv0\bmod d$, forcing $d=1$.

## Reducing every parameter to a finite interval

For $|r|\ge1$ we have $A\ge4$. If $t=0$ the tangent identity gives $A=0$. If $t\le-2$, the two sides of $2(t-A)=3z^2t(t^3+2)$ have incompatible signs. If $t=-1$, the cubic gives $z=-2N$, and the tangent gives $A=6N^2-1$, impossible modulo six. Positive $t$ must exceed $A$ because $z=0$ would imply $N=0$. Therefore $t-A\ge1$, $B\ge t^4$, and $t^3+2\le3t^3$. In the degree-nine identity these imply
$$t^8\le162N^2t^6,\qquad t^2\le162N^2,\qquad t<13N.$$
Thus $6r^2-2<13N=2739984$. Every possible integer $r$ satisfies $|r|\le700$. The case $r=0$ is already in that interval.

## Exact finite certificate

Clear denominators and choose primitive integer projective coordinates for any purported rational flex. Modulo each prime they give a nonzero common zero of the cubic and its Hessian. For $p\ge5$, the vanishing Hessian equation in the affine chart is
$$6Aj^2z-6jz^2-18Njz-2j-A^2z=0.$$
At infinity the cubic gives $jz\ne0$ and $(z/j)^3=-2$, while the Hessian requires $z/j=A$. The script exhausts both charts: an affine common zero is checked using direct residues, and a point at infinity is possible exactly when $A^3+2=0$.

Run `node research/fixed-difference/uniform-flex.mjs` from the worker directory. The first obstructing prime for each $0\le r\le700$ is at most 71. In ascending order of the obstructing prime the frequencies are
`5:280, 7:181, 11:175, 13:10, 17:18, 19:14, 23:3, 29:6, 37:1, 41:4, 43:5, 59:1, 61:1, 67:1, 71:1`.
The equation depends only on $r^2$. This covers negative parameters as well.

When the rational Jacobian is finite of order coprime to three, a rational point on $C_r$ would give a rational flex: write its hyperplane class as $3P+K$ and divide $K$ by three in the Jacobian. Hence this uniform theorem supplies the geometric obstruction for every fiber on which that independent Mordell–Weil condition can be certified.
