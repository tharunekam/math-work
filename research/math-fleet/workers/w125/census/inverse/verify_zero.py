"""Verify the complete zero-output row using finite Pell orbits, independently of certify.py."""
from math import isqrt
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
ROWS = (
    # digit, length parity, D, g, C, unit u, unit v, test modulus
    (1, 0, 2, 2, 1, 3, 2, 35),
    (1, 1, 5, 4, 1, 9, 4, 55),
    (5, 0, 10, 2, -31, 19, 6, 56),
    (6, 0, 3, 4, -39, 2, 1, 12050),
    (6, 1, 30, 4, -39, 11, 2, 1984),
)


def require(test, message):
    if not test:
        raise ValueError(message)


def is_square(n):
    return n >= 0 and isqrt(n)**2 == n


def powers(g, modulus):
    r = g*10**4 % modulus
    seen = set()
    while r not in seen:
        seen.add(r)
        r = 10*r % modulus
    return seen


def verify_pell(digit, parity, D, g, C, u, v, modulus):
    require(D*g*g == 8*digit*10**parity and C == 9-8*digit, "Wrong Pell reduction")
    require(u*u-D*v*v == 1 and u>1 and v>0, "Wrong unit")
    limit = isqrt(v*v*C) if C>0 else isqrt(u*u*(-C)//D)
    targets = powers(g, modulus)
    seeds = []
    for y in range(1, limit+1):
        x2 = D*y*y+C
        if x2<=0 or not is_square(x2):
            continue
        x = isqrt(x2)
        if min(u*x-v*D*y, u*y-v*x)>0:
            continue
        start = (x%modulus, y%modulus)
        state = start
        seen = set()
        while state not in seen:
            seen.add(state)
            a, b = state
            require(b not in targets, "Power and Pell residue classes intersect")
            state = ((u*a+v*D*b)%modulus, (v*a+u*b)%modulus)
        require(state == start, "Nonperiodic Pell cycle")
        seeds.append([x,y,len(seen)])
    return dict(digit=digit,parity=parity,D=D,g=g,C=C,unit=[u,v],modulus=modulus,
                largest_seed_y=limit,seed_orbits=seeds,distinct_target_residues=len(targets))


def main():
    raw = json.loads((HERE/"zero.json").read_bytes())
    require(raw["j"]==raw["output"]==raw["zero_index"]==raw["empty_suffix_length"]==0
            and raw["small_max"]==8 and len(raw["rows"])==9, "Incorrect zero-row archive")
    small = []
    for digit,row in enumerate(raw["rows"],1):
        live=[]
        for h in range(1,9):
            x=int(str(digit)*h)
            if is_square(8*x+1):
                n=(isqrt(8*x+1)-1)//2
                require(n*(n+1)//2==x,"Wrong index")
                live.append([h,[n,x]])
                small.append([n,x])
        require(row["b"]==digit and row["suffix"]==0 and row["small_hits"]==live and
                row["method"] in ("five","modular"), "Original run and independent check differ")

    for digit in (2,3,4,7,8,9):
        residues={k*k%25 for k in range(25)}
        require((8*11*digit+1)%25 not in residues, "Decimal suffix obstruction failed")
    require((8*5+1)%11 not in {k*k%11 for k in range(11)}, "Odd length digit five failed")
    verified=[verify_pell(*row) for row in ROWS]
    small=sorted([[0,0]]+small)
    require(small==[[0,0],[1,1],[2,3],[3,6],[10,55],[11,66],[36,666]],
            "Wrong global witness list")
    print(json.dumps(dict(input_indices_and_triangles=small,pell_cases=verified),indent=2))


if __name__=="__main__":
    main()
