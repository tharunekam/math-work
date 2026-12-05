"""Exact integer certificate for the two-square obstruction on shape (-4,12,23)."""
import json
from math import isqrt

d, m, h = 665, 13719, 532
assert m*m - d*h*h == 1
assert 166635 == 9*18515 and 42876 == 9*4764
assert 19*18515 == 35*10051 and 19*4764 - 35*2585 == 41
assert 10051 % 23 == 0 and 2585 % 23 == 9
assert 779*h*h < (2*m+2)*90**2
table = []
for b in range(90):
    q, r = divmod(35*b*b+41, 19)
    if r == 0:
        floor = isqrt(q)
        table.append([b, q, floor])
assert [row for row in table if row[2]**2 == row[1]] == [[1,4,2]]

orbit = [(2, 1)]
while True:
    a, b = orbit[-1]
    next_pair = ((m*a+35*h*b)%23, (19*h*a+m*b)%23)
    if next_pair == orbit[0]:
        break
    assert next_pair not in orbit
    orbit.append(next_pair)
good = {(a*a%23,b*b%23) for a,b in orbit}
assert all(((a*a%23,b*b%23) in good) ==
    ((((m*a-35*h*b)%23)**2%23, ((m*b-19*h*a)%23)**2%23) in good)
    for a in range(23) for b in range(23))
assert all(b2!=9 for _,b2 in good)
print(json.dumps(dict(shape=[-4,12,23],denominator=1,scope="all integer n",
    conclusion="first two squares incompatible",reduced_equation=[19,-35,41],
    pell_d=d,unit=[m,h],descent_threshold=90,threshold_comparison=[779*h*h,(2*m+2)*90**2],
    reduced_candidates=table,modulus=23,cycle=orbit,allowed_square_pairs=sorted(good),
    prescribed_second_square_residue=9),indent=2))
