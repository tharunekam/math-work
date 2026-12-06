# Two seven-divisor families at orders divisible by three

These families explain the finite lower obstructions at orders 27, 33 and 39, and extend them to infinitely many orders. Let q≥7 and put n=q+6. The seven divisors are q through q+6. For a row with index i choose an offset aᵢ from the table.

| Family | a₀,…,a₆ | Compatible values of q modulo 60 divisible by 3 | Consequence |
| --- | --- | --- | --- |
| A | 0, −1, 0, −3, −1, −3, −3 | 21, 33, 57 | F(q+6) ≥ 3q+1 |
| B | 0, −3, 0, −3, −6, −3, −6 | 3, 27, 51, and the three classes in A | F(q+6) ≥ 3q |

Choose z large enough with z≡−aᵢ (mod q+i) simultaneously. Pairwise CRT compatibility is gcd(q+i,i−j) dividing aᵢ−aⱼ for every j<i. Since 1≤i−j≤6, the conditions depend only on q modulo 60. The following finite loop reproduces the displayed residue classes.

```python
from math import gcd
for a in [(0,-1,0,-3,-1,-3,-3), (0,-3,0,-3,-6,-3,-6)]:
    print([q for q in range(0,60,3) if all(
        (a[i]-a[j]) % gcd(q+i,i-j) == 0
        for i in range(7) for j in range(i))])
```

In both families the latest predecessor is z−q, since maxᵢ(aᵢ−i)=0. The earliest third hit is z+2q for A and z+2q−1 for B, by taking minᵢ(aᵢ+2i). Strictly between those endpoints a row has precisely two possible choices, z+aᵢ and z+q+aᵢ+i. The first offsets occupy three positions in each family. The second occupy three positions as well, with offsets from z+q equal to {0,2,3} or {−2,0,2}, respectively. Every allowable assignment of the seven rows is thus confined to at most six positions. Adding one to the length of the deficient open interval proves the two lower bounds.

For the relevant residue classes these exceed the optimal six-divisor lower bound 3q−2 at n=q+6. No optimality among all seven-divisor families is asserted.
