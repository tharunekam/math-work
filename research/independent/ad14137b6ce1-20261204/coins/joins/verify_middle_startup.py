"""Replay fixed middle-height rooms from compact gate choices and explicit word counts."""
import argparse,hashlib,json
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import comb
from pathlib import Path

from chord_price import cover
from low_prefix_windows import low_price
from verify_sequential_startup import starting_rooms,bridge_guard

HERE=Path(__file__).resolve().parent

def consume_json(p):
    return json.loads(p.read_bytes())

def data_sources(stop):
    sources={}
    for p in list(HERE.glob('exact-crossings-*.json'))+list(HERE.glob('wide-crossings-*.json'))+list(HERE.glob('targeted-crossings-*.json')):
        j=consume_json(p)
        if isinstance(j,dict) and isinstance(j.get('budget_range'),list):
            for r in j['rows']:
                if r['budget']<stop:
                    sources.setdefault((r['budget']+1,r['width']),[]).append((int(r['bad']),p.name))
    for p in list(HERE.glob('scalar-tail*.json'))+list(HERE.glob('scalar-height-sweep*.json')):
        j=consume_json(p)
        if not isinstance(j,dict) or not isinstance(j.get('rows'),list):continue
        for r in j['rows']:
            if isinstance(r,dict) and 'height' in r and 'bad_upper' in r:
                sources.setdefault((r['height'],r['width']),[]).append((int(r['bad_upper']),p.name))
    for p in list(HERE.glob('pruned-b*-w*.json'))+list(HERE.glob('hard-joint-b*-w*.json')):
        j=consume_json(p)
        if isinstance(j,dict) and 'bad_upper' in j:
            sources.setdefault((j['budget']+1,j['width']),[]).append((int(j['bad_upper']),p.name))
    tables=[]
    for p in HERE.glob('finite-pressure-*-certified-*.json'):
        j=consume_json(p);assert j['certified_intervals']
        tables.append((p.name,j['tilt'],{r['l']:int(r['pressure_hex'],16) for r in j['rows']}))
    return sources,tables

def freeze(stop):
    srcs,tabs=data_sources(stop)
    start=16;out={};counts=Counter()
    source_names=set()
    for h in range(start,stop+1):
        rows=consume_json(HERE/f'height-{h}-gates.json')['rooms']
        assert str(3*h+1) in rows
        choices=[]
        for v in rows.values():
            s=v['s'];tag=v['kind']
            if tag=='fingerprint':choices.append([s,'fp']);continue
            l,w=v['l'],v['w']
            if tag=='bridge':choices.append([s,'br',l,w]);continue
            assert tag=='separated'
            asked=int(v['bad_upper'])
            candidates=[]
            if l<=4*h-9:candidates.append((0,'quarter'))
            candidates.extend(sorted(srcs.get((h,l),[]),key=lambda x:('exact-crossings-' not in x[1],x[0],x[1])))
            candidates.append((((1<<25)*237**l)//(20**l << (12*h)),'common-pressure'))
            for p,t,d in tabs:
                if l in d:candidates.append((d[l]>>(t*(h-1)),p))
            good=[(nb,p) for nb,p in candidates if nb<=asked]
            assert good,(h,s,l,asked)
            nb,p=good[0];counts[p]+=1
            if p not in ('quarter','common-pressure'):source_names.add(p)
            choices.append([s,'sp',l,w,p])
        out[h]=choices
    hashes={p:hashlib.sha256((HERE/p).read_bytes()).hexdigest() for p in sorted(source_names)}
    dest=HERE/f'middle-startup-choices-16-{stop}.json'
    dest.write_text(json.dumps({'choices':out,'source_sha256':hashes,'usage':dict(counts)},separators=(',',':'))+'\n')
    return dest

def replay(stop,dest):
    schema=consume_json(dest)
    for p,hsh in schema['source_sha256'].items():
        assert hashlib.sha256((HERE/p).read_bytes()).hexdigest()==hsh
    counts,tables=data_sources(stop)
    R=starting_rooms()
    for q,r in consume_json(HERE/'sequential-startup-through-15.json')['rows'].items():
        R[int(q)]={int(s):F(v['room']) for s,v in r.items()}
    @cache
    def exceptions(h,l,key):
        if key=='quarter':
            assert l<=4*h-9
            return 0
        if key=='common-pressure':return ((1<<25)*237**l)//(20**l << (12*h))
        assert key in schema['source_sha256']
        for val,p in counts.get((h,l),[]):
            if p==key:return val
        for p,t,d in tables:
            if p==key:return d[l]>>(t*(h-1))
        raise AssertionError((h,l,key))
    @cache
    def lower(q,j):
        if q<=2:return F(0)
        if 64*q<=7*j:return F(3,64) if j<min(R[q]) else min(F(3,64),R[q][min(max(R[q]),j)])
        assert j in R[q],(q,j)
        return R[q][j]
    totals={};digest=hashlib.sha256()
    for h in range(16,stop+1):
        m=h-1;smax=(64*h+6)//7
        wave=schema['choices'][str(h)]
        assert [r[0] for r in wave]==list(range(smax-1,3*h,-1))
        future=F(3,64);R[h]={}
        for r in wave:
            s,kind=r[:2];B=1<<s
            phase=max(lower(q,s-h+q+1) for q in range(3,h))
            if kind=='fp':
                C=sum((h-i)*comb(s,i) for i in range(h))
                W=(4**(2*m+1)-1)//3+2*C*C+1;base=max(phase,future)
            else:
                l,w=r[2:4];assert 0<l<s and 0<w<s
                if kind=='br':
                    assert l<bridge_guard(h);nb=0
                    reserve=F(3*(1<<l),2*B)+max((lower(q,s-l+bridge_guard(q)) for q in range(3,h) if bridge_guard(q)<=l),default=F(0))
                else:
                    assert kind=='sp';nb=exceptions(h,l,r[4])
                    reserve=F(4*(1<<l),3*B)+max(lower(q,s-l+2*q-2) for q in range(3,h))
                base=max(phase,future,reserve);W=1<<w
                u=low_price(s,m,l,W,base,nb) if w<l else cover(s,m,l,w,nb)[0]
                assert u<W,(h,s,kind,l,w,u-W)
            future=base+F(W+(1<<h),B);R[h][s]=future
            digest.update(f'{h},{s},{future}\n'.encode())
        assert future<F(98,100)
        totals[h]={'rows':len(wave),'first_dimension':3*h+1,'room':str(future)}
        print(h,len(wave),float(future),flush=True)
    fixed=['verify_middle_startup.py','sequential-startup-through-15.json','chord_price.py','low_prefix_windows.py','PHYSICAL_WINDOWS_AUDIT.md','BRIDGE_CENTER_DIFFERENCES.md',dest.name]
    (HERE/f'middle-startup-receipt-16-{stop}.json').write_text(json.dumps({'scope':'finite paper corridor verification','root_solved':False,'lean_certificate':False,'rows_sha256':digest.hexdigest(),'heights':totals,'input_sha256':{p:hashlib.sha256((HERE/p).read_bytes()).hexdigest() for p in fixed}},indent=2)+'\n')

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('through',type=int);p.add_argument('--freeze',action='store_true');a=p.parse_args()
    dest=freeze(a.through) if a.freeze else HERE/f'middle-startup-choices-16-{a.through}.json'
    replay(a.through,dest)
