"""Independently join 64 signed rows using the original cubic and all native forms."""
from pathlib import Path
import json
import math
import re
import verify
import network

folder=Path(__file__).resolve().parent
worker=verify.worker
extra={-304:{3,5,6,7},309:{3},-309:{3},-311:{1},317:{2,3}}
labels={
    'm304a':(-304,3,1,(17,16)), 'm304b':(-304,3,36,(13,12)),
    'm304c':(-304,3,361,None), 'm304d':(-304,3,12996,None),
    'm304e':(-304,6,4,(11,10)), 'm304f':(-304,6,9,(11,10)),
    'm309_1':(-309,3,1,(139,138)), 'p309_10609':(309,3,10609,(89,88)),
    'p317_100489':(317,3,100489,None), 'p317_3617604':(317,3,3617604,None),
}

def polynomial(raw):
    form=next(s[5:] for s in raw.splitlines() if s.startswith('FORM '))
    f=[0]*5
    for term in form.replace(' ','').replace('-','+-').split('+'):
        if not term: continue
        if 'x' in term:
            coeff,r=term.split('x'); coeff=coeff.rstrip('*'); k=int(r[1:]) if r else 1
            c=-1 if coeff=='-' else int(coeff or 1)
        else: k,c=0,int(term)
        f[k]+=c
    return f

def replay():
    root=worker/'verification'
    direct=set(); empty=set(); extraRows=set()
    for n in range(289,321):
        bad=[p for p in range(2,n+1) if n%p==0 and all(p%q for q in range(2,math.isqrt(p)+1))
             and all((x**3-x-210768)%p for x in range(p))]
        for j in (-n,n):
            if bad:
                direct.add(j); continue
            rec=json.loads((root/'filtered-midpoints-291-320'/str(j)/'local.json').read_text())
            assert rec['n']==8782 and rec['j']==j
            assert sorted(map(int,rec['traces']))==list(range(1,rec['nonneutral_classes']+1))
            assert set(rec['survivors'])==extra.get(j,set())
            (extraRows if rec['survivors'] else empty).add(j)
    assert (len(direct),len(empty),len(extraRows))==(48,11,5)
    assert set.union(direct,empty,extraRows)=={j for k in range(289,321) for j in (-k,k)}
    for j in sorted(extra): verify.verify(j)
    seen=set()
    for label,(j,i,h,reason) in labels.items():
        sub='317-units' if j==317 else '304-309-units'
        d=root/sub/label; log=(d/(label+'.log')).read_text()
        expected=verify.data['fibers'][str(j)]['cases'][str(i)]['unitCases'][str(h)][0]['reduced']
        f=polynomial(log)
        assert f==list(map(int,expected)) or f[::-1]==list(map(int,expected)), (label,f,expected)
        if reason:
            report=json.loads((d/'exponents.json').read_text())
            assert report['result']['contradiction']==dict(zip(('p','m'),reason))
            assert list(map(int,report['field']['F']))==f[::-1]
            count,steps=network.audit(log,report,list(map(int,expected)))
            print(f'{label}: {count} rebuilt finite rules, {steps} verified inference steps')
        else:
            rec=next(json.loads(s.strip()) for s in log.splitlines() if s.lstrip().startswith('["certified-nonprincipal"'))
            order,ell,chars=rec[1:]
            assert order>1 and order%ell==0 and ell>=2 and all(ell%d for d in range(2,math.isqrt(ell)+1))
            if j==317: assert order==4
            width=len(chars[0][2]); pivots={}
            for p,t,values in chars:
                assert len(values)==width and all(0<=x<ell for x in values)
                row=values.copy()
                for k in range(width):
                    if not row[k]: continue
                    if k not in pivots:
                        inv=pow(row[k],-1,ell)
                        pivots[k]=[(x*inv)%ell for x in row]
                        break
                    row=[(x-row[k]*y)%ell for x,y in zip(row,pivots[k])]
            assert len(pivots)==width,(label,pivots)
        seen.add(tuple(expected))
    all_forms={tuple(u['reduced']) for z in verify.data['fibers'].values() for c in z['cases'].values()
               for units in c['unitCases'].values() for u in units}
    assert len(all_forms)==10 and seen==all_forms
    print('64 new signed fibers: 48 original cubic, 11 native local, 5 further descents.')
    print('All 10 distinct reduced unit forms are attached to a matching global exclusion.')
    print('Added to -288..288: 641 consecutive signed midpoints, -320..320 inclusive.')

if __name__=='__main__': replay()
