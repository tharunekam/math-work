"""Solve both remaining Thue targets with one unconditional PARI number-field initialization."""
import json
from math import gcd, isqrt
from pathlib import Path
import subprocess
import sys

C = 7572528955128868381
B = 260
TARGETS = {16: 1, 784: 7}


def form(d, r, t):
    return C * (d*r*r - (259//d)*t*t)**2 - 4*(C-B)*r*r*t*t


def lift(d, p, t):
    if p % d:
        return None
    r, t = abs(p//d), abs(t)
    if r % 2 == 0 or t % 2 == 0 or gcd(r, t) != 1:
        return None
    if form(d, r, t) != 16:
        raise ArithmeticError("Incorrect homogeneous scaling")
    u = (d*r*r - (259//d)*t*t)//2
    v = (d*r*r + (259//d)*t*t)//4
    w = r*t
    x = ((C-1)//4)*u*u - 1
    if x <= 0 or (1+B*x != (C-B)*v*v
                  or 1+C*x != ((C-1)//4)*(C-B)*w*w):
        raise ArithmeticError("Incorrect lift")
    value = (1+x)*(1+B*x)*(1+C*x)
    y = isqrt(value)
    if y*y != value:
        raise ArithmeticError("Incorrect square root")
    return x, y


def main():
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    out = Path(sys.argv[1])
    out.mkdir(exist_ok=True, parents=True)
    program = f"""default(parisizemax,2000000000);
print("VERSION ", version());
c={C};
P=c*(x^2-259)^2-4*(c-260)*x^2;
print("IRREDUCIBLE ",polisirreducible(P));
iferr(T=thueinit(P,1),E,print("INITIALIZATION FAILED ",E);quit(1));
print("CERTIFIED INITIALIZATION");
N=[16,784];
for(i=1,#N,S=thue(T,N[i]); print("ROW ",N[i]," ",S));
print("COMPLETE 2");
quit
"""
    (out/"solve.gp").write_text(program, encoding="ascii")
    stdout, stderr = out/"gp.stdout", out/"gp.stderr"
    with stdout.open("w", encoding="utf-8") as sout, stderr.open("w", encoding="utf-8") as serr:
        run = subprocess.run(["gp","-f","-q","-s","256000000"], input=program,
                             text=True, stdout=sout, stderr=serr, timeout=2520, check=False)
    run.check_returncode()
    output = stdout.read_text(encoding="utf-8")
    lines = output.strip().splitlines()
    if (len(lines) != 6 or not lines[0].startswith("VERSION ")
            or lines[1:3] != ["IRREDUCIBLE 1","CERTIFIED INITIALIZATION"]
            or lines[-1] != "COMPLETE 2"):
        raise RuntimeError("Missing unconditional PARI completion; inspect gp.stdout and gp.stderr")
    found, solutions = set(), {}
    for line, (target,d) in zip(lines[3:5], TARGETS.items(), strict=True):
        tag, n, payload = line.split(" ", 2)
        if tag != "ROW" or int(n) != target:
            raise ValueError("Incorrect target")
        pairs = json.loads(payload)
        for p, t in pairs:
            if type(p) is not int or type(t) is not int or form(1,p,t) != target:
                raise ArithmeticError("Incorrect Thue solution")
            point = lift(d,p,t)
            if point is not None:
                found.add(point)
        solutions[target] = pairs
    result = {"version":lines[0], "unconditional_flag":1, "solutions":solutions,
              "additional_positive_points":sorted(found)}
    (out/"result.json").write_text(json.dumps(result,indent=2)+"\n", encoding="utf-8")
    print("Verified both unconditional Thue solution lists;", len(found), "positive lifts.")


if __name__ == "__main__":
    main()
