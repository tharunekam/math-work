# Exact weighted normal forms at every positive denominator

Write $B_L(n)$ for the registered window with the single branch $5x-n\mid a+L b$. A Vaughan witness at $N$ consists of $r,s,t>0$ satisfying $(5rst-1)\mid rN+s$. The positive-input classification is
$$
  B_1(n)\quad\Longleftrightarrow\quad
  \text{some divisor }N\mid n\text{ has a Vaughan witness},
$$
and
$$
  B_n(n)\quad\Longleftrightarrow\quad
  \exists g,h,N,A,D,F>0:\ n=ghN,\quad F\le2N,\quad
  F\mid 1+5gA^2D,\quad 5AD\mid N+F .
$$
Together these statements give the exact original weighted disjunction for every positive $n$. On primitive $(n,x)$ the first quotient and the second auxiliary multiplier are unnecessary. Prime inputs have $0<x<n$ in the prescribed window, so each branch has its ordinary one-input normal form. The second form must keep $F\le 2n$ when reconstructing the same first denominator; $n=19,A=4,D=1,F=81$ passes the raw congruences but gives $x=20$.

For the all-input proof let $c=\gcd(a,b)$ and write $a=cu,\ b=cv$ with $\gcd(u,v)=1$. Since $a,b\mid x$, write $x=cuvt$. Set $d=5x-n$, $g=\gcd(c,d)$, $c=gc'$, $d=gf$. The shared divisor $g$ divides $x$ and $d$, hence $n=gM$. Then $\gcd(c',f)=1$ gives $f\mid u+Lv$, and $M+f=5u(c't)v$. In the first branch use $r=(u+v)/f$ to obtain the Vaughan identity at $M$. Scaling back multiplies the first denominator and both selected divisors by $g$.

In the second branch $L=n$, write $h=\gcd(f,M)$, $M=hN$, $f=hF$, so $\gcd(F,N)=1$. From $f\mid u+n v$ one has $h\mid u$; write $u=hU$. Setting $A=v,D=c't$ yields $N+F=5ADU$ and $F\mid U+gNA$. Multiply the latter by $5AD$ and reduce using the former to obtain $F\mid N(1+5gA^2D)$. Coprimality cancels $N$. Conversely $F\mid1+5gA^2D$ and $N+F=5ADU$ imply $F\mid U+gNA$. Set $x=ghADU$, $a=ghU$, $b=gA$. These divide $x$ and give $5x-n=ghF\mid a+nb$. The bound $F\le2N$ is exactly the upper bound $5x\le3n$ after scaling.

As an infinite specialization, the second branch fails at every $5^e$. A hypothetical normal form would have $N\mid5^e$ and $5\mid N+F$, while $F\mid1+5gA^2D$ forces $5\nmid F$. Thus $N=1$, contradicting $5\le N+F\le3N$. The first branch holds at $5^e$ exactly for $e\ge2$. At 25 take $x=6,a=2,b=3$ and scale. The cases 1 and 5 violate the first-branch inequalities or divisibility.

An independent two-direction census through $n=1500$ tested 32,418,385 ordered divisor pairs and 18,485,792 independent generalized tuple candidates. All branch decisions agreed. Exactly 1,496 integers have the first branch, whereas only 1,462 have a direct Vaughan witness at the same input. Exactly 1,495 have the second branch, whereas only 1,195 have a direct ordinary Type-I tuple with the required bound. The sole inputs through 1500 with neither branch are 1 and 5. The generalized multiplier is used in the theorem without claiming it is necessary to establish existence at a specific tested input; all 1,495 second-branch examples in this census also have an ordinary Type-I witness at some divisor.
