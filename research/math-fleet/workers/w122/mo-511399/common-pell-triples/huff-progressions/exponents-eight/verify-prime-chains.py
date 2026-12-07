
import json
import pathlib
import subprocess
import tempfile
from collections import Counter
from itertools import combinations, product

from rational_chain import load, quick, solve

def affine_progression(rows):
    for i,j,k in combinations(range(6),3):
        if all(rows[i][t]+rows[k][t]==2*rows[j][t] for t in range(4)):
            return [i,j,k]
    return None

def verify():
    result = {'rows':[], 'total_chains':0, 'quick':0, 'resultant':0, 'collinear':[]}
    here=pathlib.Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(dir=here) as td:
        exe=pathlib.Path(td)/'chains'
        subprocess.run(['g++','-std=c++17','-O2',str(here/'six-chains.cpp'),'-o',str(exe)],check=True)
        for a,b in product(range(3,9),repeat=2):
            path=pathlib.Path(td)/'cases.txt'
            with path.open('w') as output:
                subprocess.run([str(exe),str(a),str(b),'all'],stdout=output,check=True)
            header=list(map(int,path.open().readline().split()))
            assert header[:2]==[a,b]
            counts=Counter()
            for rows in load(path):
                if quick(rows): counts['quick']+=1;continue
                tag,detail=solve(rows)
                if tag=='cleared':counts['resultant']+=1;continue
                indices=affine_progression(rows)
                assert indices is not None
                counts['collinear']+=1
                result['collinear'].append({'exponents':[a,b],'rows':rows,'indices':indices,'gcd':detail})
            qty=sum(counts.values())
            result['total_chains']+=qty
            for key in ('quick','resultant'):result[key]+=counts[key]
            result['rows'].append([a,b,header[2],header[3],qty,counts['quick'],counts['resultant'],counts['collinear']])
        return result

if __name__=='__main__':
    print(json.dumps(verify(),separators=(',',':')))
