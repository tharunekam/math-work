"""Enumerate two-line incompatibilities on the ambient fragments for supports 19 and 33."""
import argparse,hashlib,itertools,json,struct,sys
from array import array
from collections import defaultdict
from pathlib import Path
N=2187
L=[[sum((a//j+b//j)%3*j for j in (1,3,9,27)) for b in range(81)] for a in range(81)]
def add(a,b):return L[a%81][b%81]+81*L[a//81][b//81]
neg=[add(x,x) for x in range(N)]
def rep(x):return min(x,neg[x])
def arms(a,s):return sorted({a,rep(add(a,s)),rep(add(neg[a],s))})
def key(a,s):return arms(a,s)[0]*N+s
def main():
    cli=argparse.ArgumentParser();cli.add_argument('work',type=Path);cli.add_argument('bank',type=Path);cli.add_argument('out',type=Path)
    cli.add_argument('--fragments',type=int,nargs='+',default=[0,1])
    args=cli.parse_args();w=args.work
    num=(19,33);native=args.bank.read_bytes()
    assert hashlib.sha256(native).hexdigest()=='1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5'
    raw=(w/'export.groups').read_bytes();flags=(w/'physical-6118.bin').read_bytes()
    ids=array('I');ids.frombytes(raw)
    if sys.byteorder!='little':ids.byteswap()
    assert hashlib.sha256(raw).hexdigest()=='ddfe403b4d391148c762bff80bbf104763f29bb373b1ca7c0f6cd0f404781a93'
    assert hashlib.sha256(flags).hexdigest()=='6118b3248ead3ff9804931b764cefa738409f2d417ba3339c8508da0816971ea'
    b=bytearray(len(flags))
    for k,v in zip(ids,flags):
        if v:b[k]|=v
    original={int(x):int(y) for x,y in (q.split() for q in (w/'native-initial.txt').read_text().splitlines())}
    original_families={key(d,s) for d,s in original.items()}
    models={s:[] for s in num};pool=defaultdict(set)
    for sup,n,*vec in struct.iter_unpack('<BH'+'HH'*13,native):
        if sup not in models:continue
        cells=list(zip(vec[::2],vec[1::2]));keys=frozenset(key(d,s) for d,s in cells)-original_families
        g=sum(1<<d for d,s in cells);h=sum(1<<d for d,s in cells if not s)
        models[sup].append((n,g,h,keys))
        for k in keys:pool[k].add(sup)
    positives=defaultdict(dict);negatives=defaultdict(dict);single={}
    for k in sorted(pool):
        c,s=divmod(k,N)
        for d in arms(c,s):
            for f in args.fragments:
                for x in range(N):
                    if flags[f*N+x]!=1:continue
                    for u in (d,neg[d]):
                        y=add(x,u);z=add(s,neg[add(x,y)])
                        if y>=z:continue
                        p,q=ids[f*N+y],ids[f*N+z];vp,vq=b[p],b[q]
                        edge=(f,x,y,z,d,s)
                        if vp and vq and vp!=vq:single.setdefault(k,edge)
                        if bool(vp)==bool(vq):continue
                        target,value=(q,vp) if vp else (p,vq)
                        (positives if value==1 else negatives)[target].setdefault(k,edge)
    clauses={}
    for k in positives.keys() & negatives.keys():
        for u,e in positives[k].items():
            for v,h in negatives[k].items():
                if not ((19 in pool[u] and 33 in pool[v]) or (33 in pool[u] and 19 in pool[v])):continue
                if u==v:single.setdefault(u,[e,h]);continue
                kk=(min(u,v),max(u,v))
                if kk not in clauses:clauses[kk]=[list(e),list(h),k]
    coverage=defaultdict(int);geometric=0;filtered=0;single_block=0
    for a,m,h,cs in models[19]:
        for o,n,j,ts in models[33]:
            both=m&n
            if both and (both&(both-1) or not both&h&j):continue
            geometric+=1
            if (cs|ts)&single.keys():single_block+=1;continue
            triggers={tuple(sorted((u,v))) for u in cs for v in ts if (min(u,v),max(u,v)) in clauses}
            if triggers:filtered+=1
            for pair in triggers:coverage[pair]+=1
    used=[{'families':list(uv),'positive':edges[0],'negative':edges[1],'common_class':edges[2],'compatible_native_pairs':coverage[uv]} for uv,edges in sorted(clauses.items()) if coverage[uv]]
    result={'specimen':323,'supports':[19,33],'fragments':args.fragments,'frozen_native_counts':[len(models[k]) for k in num],'unique_nonoriginal_orbits':len(pool),'direct_singletons':sorted(single),'all_distinct_binary_clauses':len(clauses),'clauses_on_matched_pairs':used,'geometrically_eligible_row_pairs':geometric,'pairs_removed_by_binary_clauses':filtered,'pairs_removed_by_singletons':single_block}
    args.out.write_text(json.dumps(result,separators=(',',':'))+'\n')
    print('models',result['frozen_native_counts'],'orbits',len(pool),'binary',len(clauses),'cross-compatible',len(used),'pairs',geometric,'ruled out',filtered,'singleton',len(single),'size',args.out.stat().st_size,flush=True)
if __name__=='__main__':main()
