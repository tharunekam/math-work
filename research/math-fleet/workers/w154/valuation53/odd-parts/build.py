"""Select irredundant divisibility exclusions and store their prime certificates."""
import json
from itertools import groupby
from math import prod
from pathlib import Path
import sys
import sympy

root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent))
from build_square_chains import candidates


def choose(hits):
    result=[]
    for d,group in groupby(sorted(hits),lambda row:row[0]):
        if any(d%row['d']==0 for row in result):continue
        options=[]
        for _,p in group:
            try:paths,r=candidates(p)
            except ValueError:continue
            vals=set().union(*paths)|{r};score=(len(vals),sum(q.bit_length() for q in vals),p)
            options.append((score,{'d':d,'seed':p,'paths':paths,'terminal':r}))
        if options:result.append(min(options,key=lambda pair:pair[0])[1])
    return result


def certificate():
    rows=[];lucas={}
    for ln in (root/'hits-large.jsonl').read_text().splitlines():
        x=json.loads(ln);rows.extend({'k':x['k'],**row} for row in choose(x['hits']))
    def prove(p):
        if p<30000 or p in lucas:return
        factors=sorted((int(v),int(e)) for v,e in sympy.factorint(p-1).items());g=int(sympy.primitive_root(p))
        for r,_ in factors:prove(r)
        assert prod(r**a for r,a in factors)==p-1 and pow(g,p-1,p)==1
        lucas[p]={'g':g,'factors':factors}
    for row in rows:
        for p in set().union(*row['paths'])|{row['terminal']}:prove(p)
    return {'base':53,'rows':rows,'lucas':lucas}


if __name__=='__main__':
    data=certificate();(root/'certificate.json').write_text(json.dumps(data,indent=2)+'\n')
    for k,group in groupby(data['rows'],lambda r:r['k']):print(k,[r['d'] for r in group]);
