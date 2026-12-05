import json
import subprocess
from fractions import Fraction
from math import ceil, isqrt, prod
from pathlib import Path

here=Path(__file__).resolve().parent
exe=here/'bounded-replay'
subprocess.run(['g++','-std=c++17','-O3',str(here/'bounded-replay.cpp'),'-o',str(exe)],check=True)
for path in sorted(here.parent.glob('uniform-sharp-18-19.json')):
    obj=json.loads(path.read_text()); rows=obj['rows']; M=2**50; N=2**obj['bits']
    inp=[f"{obj['bits']} {obj['cellBits']} {obj['radius']} {len(rows)}"]
    for row in rows:
        k=row['k']; P=row['P']
        assert P**obj['den'] <= 2**(obj['num']*k) < (P+1)**obj['den']
        ps=[p for p in range(2,P+1) if all(p%q for q in range(2,isqrt(p)+1))]
        cs=[1]
        for p in ps:
            cs=[(p-1)*a+b for a,b in zip(cs+[0],[0]+cs)][:17]
        tail=1-Fraction(sum(cs),prod(ps)); tu=ceil(M*tail)
        err=tu+ceil(Fraction(len(ps)*(N+1),4096))
        assert (len(ps),tu,err)==(row['prime_count'],row['tail_units'],row['absolute_error_units'])
        inp.append(f'{k} {P} {err}')
    outputs=subprocess.run([str(exe)],input='\n'.join(inp)+'\n',text=True,capture_output=True,check=True)
    lines=outputs.stdout.splitlines(); assert len(rows)==len(lines)
    for line,row in zip(lines,rows):
        expected=[row['k']]+[rec[key] for rec in row['results'] for key in ('retained','runs','longest')]
        assert list(map(int,line.split()))==expected,(path,line,expected)
    print(path.name, len(rows),'rows exact independent replay',flush=True)
