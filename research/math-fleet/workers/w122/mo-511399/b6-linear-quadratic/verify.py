"""Certify the simultaneous linear and quadratic B6 marks with PARI/GP."""
import itertools
import json
import math
from pathlib import Path
import subprocess
import sys

out = Path(sys.argv[1])
out.mkdir(exist_ok=True, parents=True)
divisors = sorted(math.prod(part) for k in range(5)
                  for part in itertools.combinations([2, 3, 11, 19], k))
gp = """P=x^4+36*x^3-158*x^2-36*x+3361;
if(!polisirreducible(P),error("reducible quartic"));
T=thueinit(P,1);
"""
gp += "\n".join(f"print([{g},thue(T,{g*g})]);" for g in divisors)
run = subprocess.run(["gp", "-q", "-f"], input=gp+"\nquit\n", text=True,
                     capture_output=True, check=True)
(out/"pari-output.txt").write_text(run.stdout+run.stderr, encoding="utf-8")
rows = [json.loads(line) for line in run.stdout.splitlines() if line.strip()]
assert [g for g, pairs in rows] == divisors
lifts = []
for g, pairs in rows:
    for p, q in pairs:
        A, B = p*p-18*p*q-q*q, p*p+41*q*q
        assert 2*B*B-A*A == g*g
        if q <= 0 or math.gcd(p, q) != 1 or math.gcd(A, B) != g:
            continue
        a, b = A//g, B//g
        if a <= 0 or b <= 0 or a == b:
            continue
        assert a*a-2*b*b == -1
        v = 2*a*b
        root = math.isqrt(20*v+41)
        if root*root != 20*v+41 or (5*v-10)%48 or root%3:
            continue
        parameter = (5*v-10)//48
        if parameter > 0:
            linear, quadratic = 24*parameter+10, 576*parameter**2+240*parameter+28
            assert root**2 == 8*linear+1
            assert math.isqrt(8*quadratic+1)**2 == 8*quadratic+1
            lifts.append([parameter, root, 5*(a*a+2*b*b)])
result = {"polynomial":[1,36,-158,-36,3361], "unconditional_thueinit_flag":1,
          "targets":[{"g":g,"right_hand_side":g*g,"pairs":pairs} for g,pairs in rows],
          "positive_parameters":sorted(lifts), "equal_conic_parameters":[0]}
(out/"certified.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
print(json.dumps(result))
