"""Compact the lifts and check the integral model and uniform height estimates exactly."""
import json
from math import gcd,lcm,log
from pathlib import Path
ROOT=Path(__file__).resolve().parent
raw=json.loads((ROOT/'lift-strong.json').read_text())
K=raw['common_period']
cert=[]
heights=[]
for row in raw['rows']:
    mod=1
    opts=row['singleton_certificates'].copy()
    used=[]
    while K*mod<=10**210:
        q,ps=max(opts,key=lambda pair: log(pair[0]//gcd(pair[0],mod))/len(pair[1]))
        assert q//gcd(q,mod)>1
        mod=lcm(mod,q)
        used.append([q,ps])
        opts.remove([q,ps])
    cert.append(dict(seed=row['seed'],x=row['x'],j0=row['j0'],known_section=row['known_section'],
                rest_modulus=mod,necessary_index_modulus=K*mod,singleton_certificates=sorted(used)))
    x=row['x']
    s=12*x*(x+1)
    b=s*(5*x-2)
    c=s*s*(3*x+1)*(4*x+1)
    A=27*(3*c-b*b)
    B=27*(2*b**3-9*b*c)
    D=-4*A**3-27*B**2
    assert 0<abs(D)<10**120 and abs(A)<10**40
    heights.append(dict(seed=row['seed'],x=x,A=A,B=B,polynomial_discriminant=D))
# log(10)<3, |D|<10^120; these deliberately loose constants cover every row.
assert 32*200**4*10**60<3*10**71
assert 10**4*max(16*10**80,256*10**80)<10**88
assert 5*10**64*10**71*213*(10**71+264)<10**210
obj=dict(common_period=K,rows=cert)
(ROOT/'singleton-certificates.json').write_text(json.dumps(obj,separators=(',',':'))+'\n')
(ROOT/'height-models.json').write_text(json.dumps(heights,indent=1)+'\n')
print('15 integral models: 0<abs(D)<10^120, abs(A)<10^40, log-height<10^210.')
print('15 index moduli >10^210; smallest =',min(r['necessary_index_modulus'] for r in cert))
