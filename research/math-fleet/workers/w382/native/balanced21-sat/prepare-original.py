"""Encode two physical halves of population at least 21 using the existing exact threshold circuit."""
from pathlib import Path
import hashlib,json,runpy
root=Path(__file__).resolve().parent
source=root.parent/'cover24_cnf.py'
formula=runpy.run_path(str(source))['formula']
variables,half=formula(45,21,())
def right(literal):
    n=abs(literal)
    value=n+45 if n<=45 else n+variables
    return value if literal>0 else -value
def left(literal):
    n=abs(literal);value=n if n<=45 else n+45
    return value if literal>0 else -value
clauses=[[left(x) for x in row] for row in half]+[[right(x) for x in row] for row in half]
cross=[]
for d in range(1,30):
    for a in range(90-3*d):
        if a<45<=a+3*d:
            row=[-(a+1+k*d) for k in range(4)]
            clauses.append(row);cross.append([a,d])
nvars=2*variables
assert max(abs(x) for row in clauses for x in row)==nvars
cnf=root/'balanced42.cnf'
cnf.write_text(f'p cnf {nvars} {len(clauses)}\n'+''.join(' '.join(map(str,row))+' 0\n' for row in clauses))
receipt=dict(width=90,half_width=45,half_lower_bound=21,variables=nvars,clauses=len(clauses),
             crossing_rows=len(cross),encoder_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
             cnf_sha256=hashlib.sha256(cnf.read_bytes()).hexdigest())
(root/'formula.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(receipt,flush=True)
