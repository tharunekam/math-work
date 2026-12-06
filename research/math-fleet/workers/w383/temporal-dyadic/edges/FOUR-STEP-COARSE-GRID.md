# Four-step decomposition on the physical spatial sublattice

Write x(s,i) for the genuine single-black-seed Rule 30 orbit. Let C(s,i) equal
x(s,i)x(s,i+1) on −s+3 ≤ i ≤ s−4, and zero elsewhere. The nonlinear forcing
outside C consists of the disjoint left ray L=[s≥2,i=−s] and three right rays
R=[s odd]([i=s−1]+[i=s−2])+[s≡3 mod 4][i=s−3], with addition in F₂.
The first two physical rows are included.

For b=0,1,2,3 define U(m,j)=x(4m+b,4j). Four iterations of the additive
part give U(m+1,j)=U(m,j−1)+U(m,j)+U(m,j+1)+V(m,j)+E(m,j).
Here V is the four-step response to C at the same spacetime point. For each
of L,R,C its response is obtained by sampling source ages 4m+b+u, u=0…3,
at offsets from 4j in the following four lists, respectively.

| u | offsets |
|---|---|
|0|−3,−2,0,2,3|
|1|−2,0,2|
|2|−1,0,1|
|3|0|

The regrouped boundary E has a sparse description everywhere on the new grid.
Its L component is [j=−m]+[m=0]([b=0,j=0]+[b=1,j=−1]).
Its R component is [b=1]([j=m]+[j=m−1]). These identities follow on inserting
the ray positions in the four lists. The included independent replay tests both
components at every potential position for the first 65 macro-steps and four
phases; outside the sampled spatial range finite propagation makes both zero.

Let P=1+X+X² and Q_q=1+P+…+P^(q−1) over F₂. A running coarse source at
j=m+a has solution [X^(q−1−j+a)]Q_q at time q. A unit source at (0,a) has
solution [X^(q−1−j+a)]P^(q−1) at q≥1. Reflection handles j=−m.
At j=0 the two unshifted traveling sources at b=1 cancel, leaving the
shifted source and its initial impulse. Their sum is
[X^(q−2)](Q_q+P^(q−1))=[X^(q−2)]Q_(q−1)=τ(q−1).
The center for b=0 receives τ(q)+1 from the boundary, and b=2,3 receive τ(q).
Here τ(q)=[X^(q−1)]Q_q is the Thue–Morse bit. The actual homogeneous
coarse initial state has just its central bit x(b,0), because b<4.
Thus for q≥1 the genuine center at each of the four residue classes is
a specified signed Thue–Morse track plus the zero-initial coarse evolution
with source V. The remaining task is to control this physical interior parity.
This calculation neither assumes nor proves such control.
