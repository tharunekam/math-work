# A varying-parameter family through a known five-input curve

For every integer $n\ge1$ put $B=3n$, $s=B^2$, $b=(4s-3)/3$, $M=B(s-4)$, and $c=M^2b^3+3BM b^2+3(s-1)b+1$. The distinct positive integers $1,b,c$ give at least four distinct positive square-producing inputs:
$$u=s-2B,\quad v=s+2B,\quad x=4s-7=3b-4,\quad m=(c-1-b)/b.$$
The standard Chebyshev identities give $u,v,m$. Indeed $cu+1=(bu+1)(Mb+B-1)^2$, likewise at $v$ with $+1$, and at $m$ one has $cm+1=(m+1)(bm+1)$. All coefficients and marks are integral for $3\mid B$.

For the additional input, define $L=16s^3-88s^2+117s-27$. Direct expansion gives
$$x+1=2(2s-3),\quad bx+1=8(2s-3)(s-1)/3,\quad 27(cx+1)=(s-1)L^2.$$
The full square root is $4(2s-3)(s-1)L/9$. All four inputs are distinct: $0<u<v<x$ for $B\ge3$, and $m=M^2b^2+3BM b+3s-4>x$ since $M^2b^2>s$.

At $n=1$ the triple is $(1,11,316075)$ with inputs $3,15,29,28733$. The published fifth input $237629$ gives square root $215993943360$. This point is also recorded in projective-grids/five-projective-three-ten.jsonl in the earlier worker source, credited to Petričević. At $n=6$ the construction supplies the previously found fourth input $1289$ for $(1,431,2656355669720680)$. The four-mark identity applies at every positive $n$; a fifth point for general $n$ requires further proof. [Original problem](https://mathoverflow.net/questions/511399)

The extra fixed mark $s-4$ from the Pell condition cannot occur. It would require $t^2-(s-3)z^2=3$ with $t=B(s-1)(4s-15)/3$. Then $s-3$ divides $s(s-1)^2(4s-15)^2-27$, whose value at $s=3$ is 81. Only $n=1,2,3$ can remain by size; their values $s-3=6,33,78$ all fail divisibility by 81.
