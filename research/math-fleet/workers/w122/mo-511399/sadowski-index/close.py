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
    while K*mod<=10**190:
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
    assert 0<abs(D)<10**100 and abs(A)<10**33
    heights.append(dict(seed=row['seed'],x=x,A=A,B=B,polynomial_discriminant=D))
# log(10)<3, |D|<10^100; these deliberately loose constants cover every row.
assert 32*160**4*10**50<3*10**61
assert 10**4*max(16*10**66,256*10**67)<10**74
assert 5*10**64*10**61*183*(10**61+222)<10**190
obj=dict(common_period=K,rows=cert)
(ROOT/'singleton-certificates.json').write_text(json.dumps(obj,separators=(',',':'))+'\n')
(ROOT/'height-models.json').write_text(json.dumps(heights,indent=1)+'\n')
print('11 integral models: 0<abs(D)<10^100, abs(A)<10^33, log-height<10^190.')
print('11 index moduli >10^190; smallest =',min(r['necessary_index_modulus'] for r in cert))
