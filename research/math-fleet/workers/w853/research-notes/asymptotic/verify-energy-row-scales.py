import json
import math
from pathlib import Path

UNIT = 1000000

def check_order(row, natural, old):
    n = row["n"]
    a = [0] + [j for j in range(1,n) for _ in range(2)][:n-1]
    b = [j for j in range(1,n) for _ in range(2)][:n-1] + [n]
    mid = sorted(range(n), key=lambda j: (abs(2*j-(n-1)), j))
    budget=old["energyThreshold"]-2
    assert row["energyUpperUsed"]==budget
    maximum=max((n*(n-1))//2-h*(n-1-h)+math.isqrt(2*h*budget) for h in range((n-1)//2+1))
    assert row["uniformMaximumRowSum"]==maximum
    smallest = 2*UNIT
    worst = None
    for cell in range(200,800):
        low, high = cell*5000, (cell+1)*5000
        t, upper, theta = 0, UNIT, 0
        for _ in range(24):
            if theta >= UNIT:
                break
            budget = n*(UNIT-theta)
            residual = [min(high-theta,max(0,budget-i*(high-theta))) for i in range(n)]
            masses = [theta]*n
            for j, x in zip(mid,residual):
                masses[j] += x
            assert sum(masses) == n*UNIT
            partial = 0
            pair = 0
            for x in masses[:-1]:
                partial += x
                pair += 2*partial*(n*UNIT-partial)
            row_min = sum(m*v for m,v in zip(a,[theta+x for x in residual]))
            comp_min = (n*n-maximum)*theta+sum(m*v for m,v in zip(b,residual))
            t = max(t,pair//(UNIT*n**3),(low*row_min)//(UNIT*n*n))
            upper = min(upper,UNIT-comp_min//(n*n))
            new_floor = (t*UNIT)//upper
            if new_floor <= theta:
                break
            theta = new_floor
        if theta < UNIT:
            scaled = t*UNIT**2//upper**2
            if scaled < smallest:
                smallest = scaled
                worst = dict(cell=cell,t=str(t),U=str(upper))
    assert row["squaredScaleMillionths"] == smallest and row["worstCell"] == worst
    def good(L):
        numerator = L*(256*smallest-UNIT)
        denominator = 256*UNIT*n*n
        scale = math.factorial(8)*denominator**8
        series = sum(math.factorial(8)//math.factorial(j)*numerator**j*denominator**(8-j) for j in range(9))
        return int(natural["units"])*series > int(natural["normalizedUpper"])*scale
    energy=row["energyThreshold"]
    assert energy%2==0 and good(energy) and not good(energy-2)
    return [n,smallest,energy]

if __name__ == "__main__":
    here=Path(__file__).resolve().parent
    data=json.loads((here/"energy-row-scales.json").read_text())
    ref=json.loads((here/"../../arithmetic/natural-normalized-21-169.json").read_text())
    refs={r["order"]:r for r in ref["rows"]}
    old={r["n"]:r for r in json.loads((here/"finite-box-scales.json").read_text())["rows"]}
    verified=[check_order(row,refs[row["n"]],old[row["n"]]) for row in data["rows"]]
    print(json.dumps({"orders":[r[0] for r in verified],"fullCellComparisons":600*len(verified),"arithmetic":"independent cap filling, grouped-row sums, cumulative cut identity and integer Taylor polynomial","lowerThresholdsVerified":len(verified),"originalRootVerdict":None},indent=2))
