"""Compare rigorous dyadic terminal envelopes at all upper leaves."""
import json
from collections import Counter
from fractions import Fraction as F
from math import prod
from pathlib import Path
from trace import trace

root=Path(__file__).resolve().parent
target=F(4196191,4194304)

def trial(row):
    w=row['w']
    d=trace(w,53,row['group']!=0)
    c=d['config']
    base=F(*c['base'])
    caps=[F(*ent['value']) for ent in d['caps']]
    wanted={}
    for node in d['nodes']:
        if node['kind']!='upper': continue
        L=node['L']
        room=target/(F(*node['ratio'])*base*caps[node['capacity']])
        if L not in wanted or room<wanted[L]: wanted[L]=room
    imax=max(5,66//(w.bit_length()-1))
    ws=[w**i for i in range(imax+1)]
    t=F(*c['tailCap'])
    for k in range(24,81):
        cut=2**k
        tail=t
        smalltrials=0
        for wi in ws:
            x=2*wi
            for _ in range(100):
                if x>=cut:
                    tail*=F(x,x-4)
                    break
                smalltrials+=1
                x*=2
        # Tests on the row's literal finite pool below the cutoff.
        small=sorted((p for p in c['terminals'] if p+1<cut),reverse=True)
        ix=0
        for L,limit in sorted(wanted.items(),reverse=True):
            while ix<len(small) and small[ix]>=L:
                p=small[ix];tail*=F(p+1,p-1);ix+=1
            if tail>=limit:break
        else:
            return dict(w=w,cutoff_bits=k,exact_terminal_trials=smalltrials,full_trials=100*len(ws),upper_leaves=row['upper'])
    raise RuntimeError(w)
if __name__=='__main__':
    rows=json.loads((root/'reference.json').read_text())['rows']
    res=[]
    for row in rows:
        res.append(trial(row))
        if len(res)%30==0 or len(res)==len(rows):
            summary=dict(rows=len(res),upper=sum(v['upper_leaves'] for v in res),trials=sum(v['exact_terminal_trials'] for v in res),baseline=sum(v['full_trials'] for v in res),cutoff_bits=dict(sorted(Counter(v['cutoff_bits'] for v in res).items())))
            (root/'dyadic-summary.json').write_text(json.dumps(summary,indent=2)+'\n')
            print(len(res),summary['trials'],flush=True)
    (root/'dyadic-rows.json').write_text(json.dumps(res,separators=(',',':'))+'\n')
