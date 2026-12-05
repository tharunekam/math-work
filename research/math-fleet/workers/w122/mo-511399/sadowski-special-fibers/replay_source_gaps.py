"""Rebuild every source gap with integer intervals and an indexed norm enumerator."""
from pathlib import Path
from math import isqrt
from wide_gap_replay import make,check_gap,K,L2,lograt
from stream_unit import stream_unit
from indexed_norm import indexed_records
import json,sys
root=Path(__file__).resolve().parent

def log_at_scale(x,n,upper):
    bits=max(0,x.bit_length()-2200)
    a=(x>>bits)+int(upper and bits>0)
    return lograt(a,n)[int(upper)]+bits*L2[int(upper)]
def log_enclosure(u,v,D):
    assert v>=0
    s=isqrt(D*K*K);assert s*s<D*K*K<(s+1)**2
    return log_at_scale(u*K+v*s,K,False),log_at_scale(u*K+v*(s+1),K,True)

def verify(t,j):
    rec=json.loads((root/f'paired-source-{t}-{j}.json').read_bytes())
    legs=[]
    for row in rec['legs']:
        arg=[row['bits'],row['D'],*row['pair'],row['period']]
        v=make(rec['abc'],arg,row['period'],stream_unit,indexed_records,log_enclosure)
        assert len(v[1])==row['seeds'];legs.append(v)
    na,nb,dg=check_gap(*legs,rec['gap'],rec.get('exponent_bound',10**201))
    out=dict(t=t,class_id=j,representatives=[na,nb],pairs=na*nb,digest=dg,maximum_denominator=rec['gap']['max_q'])
    (root/f'paired-source-replay-{t}-{j}.json').write_text(json.dumps(out,separators=(',',':'))+'\n'); print('REPLAY',t,j,na*nb,flush=True)
if __name__=='__main__':
    for j in map(int,sys.argv[2:]):verify(int(sys.argv[1]),j)
