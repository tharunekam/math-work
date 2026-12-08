"""Extend both positive legs of every 3x3 subcore of a marked square-legged 5x4, over all anchors."""
import argparse
from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
import json,math,subprocess,time
from pathlib import Path
from asymmetric_report import certificate
from catalog_external_seeds import normalize
from pyth_core_lift import canonical,pyth
from pyth_extend_grid import height

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--sources',type=Path,nargs='+',required=True);p.add_argument('--extra-cores',type=Path,nargs='*',default=[])
    p.add_argument('--replay-raw',type=Path);p.add_argument('--height',type=int,required=True);p.add_argument('--binary',type=Path,required=True);p.add_argument('--out',type=Path,required=True)
    o=p.parse_args();cores=set();sources=[];start=time.monotonic()
    for f in o.sources:
        buf=f.read_bytes();data=json.loads(buf)
        for chart in data['charts']:
            l=[1/F(z) for z in chart['four_legs'][1:]];r=list(map(F,chart['five_legs'][1:]))
            for t in combinations(r,3):cores.add(canonical(l,t))
        sources.append(dict(name=f.name,sha256=sha256(buf).hexdigest()))
    for f in o.extra_cores:
        for row in f.read_text().splitlines():
            if not row.startswith('core '):continue
            _,a,b,*v=row.split()
            for three in combinations(map(F,v),3):cores.add(canonical(three,[F(1),F(a),F(b)]))
    cores=sorted(cores);requested=defaultdict(list);expect=defaultdict(set)
    for j,(L,R) in enumerate(cores):
        for side,(a,b) in enumerate(((L,R),(R,L))):
            for anchor in a:
                key=tuple(sorted(q/anchor for q in a if q!=anchor));requested[key].append((j,side,anchor))
                for t in b:
                    assert pyth(t*anchor)
                    if height(t*anchor)<=o.height:expect[key].add(t*anchor)
    keys=sorted(requested);payload=''
    for i,key in enumerate(keys):
        payload+=' '.join(map(str,[i,*[z for t in (*key,key[1]) for z in (t.numerator,t.denominator)]]))+'\n'
    print('cores',len(cores),'searches',len(keys),flush=True)
    if o.replay_raw:
        raw=o.replay_raw;text=raw.read_text()
    else:
        run=subprocess.run([o.binary.resolve(),str(o.height)],input=payload,text=True,capture_output=True,check=True)
        raw=Path(str(o.out)+'.raw');text=run.stdout;raw.write_text(text)
    recovered=defaultdict(set);extra=defaultdict(set);blocks=[]
    for line in text.splitlines():
        tag,*v=line.split();v=list(map(int,v))
        if tag=='block':blocks.append(v);continue
        i,n,d=v;t=F(n,d);key=keys[i];assert height(t)<=o.height;recovered[key].add(t)
        for j,s,a in requested[key]:
            y=t/a;left,right=cores[j];base,fixed=(left,right) if s==0 else (right,left)
            assert all(pyth(x*y) for x in base)
            if y not in fixed:extra[j,s].add(y)
    assert all(v<=recovered[k] for k,v in expect.items())
    near=[];full=[];seen=set();bridges=0;almost=[]
    def save(l,r,j):
        rr=[F(0),*[1/(z*z) for z in l]];cc=[F(0),*[z*z for z in r]]
        if len(rr)==len(cc)==5:
            w=certificate(rr,cc);print('FIVE',json.dumps(w),flush=True);full.append(w);return
        if len(rr)>len(cc):rr,cc=cc,rr
        mark=tuple(x/max(cc) for x in sorted(cc)),tuple(x/max(cc) for x in sorted(rr))
        if mark in seen:return
        seen.add(mark);near.append(normalize(cc,rr,dict(source='three-leg direct extension on marked rectangle',core=j)))
    for j,(L,R) in enumerate(cores):
        els=extra[j,1];ers=extra[j,0]
        for e in els:save([*L,e],R,j)
        for e in ers:save(L,[*R,e],j)
        for e in els:
            for d in ers:
                bridges+=1
                if pyth(e*d):save([*L,e],[*R,d],j)
                else:
                    legs=[F(0),*[1/z for z in L],1/e];cols=[F(0),*R,d]
                    den=math.lcm(*(z.denominator for z in legs+cols))
                    A=[int(z*den)**2 for z in legs];B=[int(z*den)**2 for z in cols]
                    roots=[[math.isqrt(a+b) for b in B] for a in A]
                    missing=[(i,k) for i,a in enumerate(A) for k,b in enumerate(B) if roots[i][k]**2!=a+b]
                    assert missing==[(4,4)] and len(set(A))==len(set(B))==5
                    almost.append(dict(core=j,rows=A,columns=B,integer_floor_roots=roots,missing=missing,missing_sum=A[-1]+B[-1]))

    st=dict(sources=sources,height=o.height,cores=len(cores),configured_anchors=sum(map(len,requested.values())),distinct_native_searches=len(keys),
            recovered_controls=sum(map(len,expect.values())),native_blocks=blocks,raw_sha256=sha256(raw.read_bytes()).hexdigest(),positive_locations=sum(map(len,extra.values())),
            connected_bridges=bridges,twenty_four_cells=almost,rational_charts=len(near),full=full,seconds=time.monotonic()-start)
    Path(str(o.out)+'.json').write_text(json.dumps(st,indent=2)+'\n');Path(str(o.out)+'.seeds.json').write_text(json.dumps(near,indent=2)+'\n')
    print(st,flush=True)
if __name__=='__main__':main()
