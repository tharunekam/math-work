"""Validate the saved residual polynomial fields and identify the finite Gaussian phase."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from collections import Counter
import json


def run():
    directory=Path(__file__).resolve().parent/'strata';counts=Counter();vset=set()
    for h,t in ((2,4),(3,3),(4,2),(5,2)):
        for e,s in product(range(t),range(1+(h%2==0))):
            row=json.loads((directory/f'{h}-{t}-{e}-{s}.json').read_text())
            assert (h,t,e,s)==tuple(row[k] for k in ('h','t','e','s'))
            totals=row['counts'];assert totals.get('first_pair_assignments',0)==totals.get('excluded_assignment',0)+len(row['unresolved']);counts.update(totals)
            for r in row['unresolved']:
                assert (h,t,e,r['degree'])==(4,2,1,2)
                p,=r['factors'];lead,lin,c=p;assert lead==[[1,1]] and lin==[]
                # Descending coefficients in 1,zeta8,zeta8^2=i of the constant term.
                imag,other,real=[-F(a,b) for a,b in c];assert other==0 and sorted(map(abs,(real,imag)))==[F(3,5),F(4,5)]
                vset.add((real,imag));counts['equivalent_gaussian_phase']+=1
    return {'counts':dict(counts),'oriented_phases':[[str(x),str(y)] for x,y in sorted(vset)]}


if __name__=='__main__':print(json.dumps(run(),indent=2))
