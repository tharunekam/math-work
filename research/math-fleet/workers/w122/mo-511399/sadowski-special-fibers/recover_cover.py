"""Recover rational generators by searching every missing two-covering class."""
from fractions import Fraction
from math import prod,isqrt
from itertools import combinations
import base64,gzip,json,subprocess,sys
import local_rank
from higher_descent import sampled_local
from integral_classes import kernel,mask,integer
from cover_classes import known_classes
from cover_atlas import build
from search_atlas import verify
from segments import rank_rows
from prescribed_rank import root
from special_fiber_rank import gp
from stream_wide import data_index

def rank_record(idx,abc):
    shard=idx%8
    for r in rank_rows(root,shard):
        if r['abc']==abc:return r
    begin=(idx//8)//50*50
    fn=root/'wide-global'/f'shard-{shard}-from-{begin:04d}.json.gz.b64'
    records=json.loads(gzip.decompress(base64.b64decode(fn.read_bytes())))
    return next(r for i,r,p in records if i==idx and r['abc']==abc)

def classes(abc,points):
    a,b,c=abc;e=[-a*b,-a*c,-b*c]
    original=local_rank.local
    try:
        local_rank.local=sampled_local
        sel=local_rank.bound_roots(e,max(abs(v-w) for v,w in combinations(e,2)))
    finally:local_rank.local=original
    S,vs=kernel(sel);n=len(S);old=known_classes(e,S,points);assert old.issubset(set(vs));ds=[]
    for v in sorted(set(vs)-old):
        u,w=v&((1<<n)-1),v>>n
        ds.append([integer(k^mask(z,S),S) for k,z in ((u^w,b*c),(w,a*c),(u,a*b))])
    return sel,S,old,ds

def charts(abc,pr,ds):
    jobs=[(r,d,i,(i+1)%3,(i+2)%3) for r,d in enumerate(ds) for i in range(3)]
    program=build+'\n'.join(f'makechart({abc},{d},{i+1},{j+1},{k+1},{pr});' for _,d,i,j,k in jobs)+'\n'
    p=subprocess.run([str(gp),'-fq','-s','96000000'],input=program,text=True,capture_output=True,check=True)
    assert not p.stderr.strip(),p.stderr[:700]
    lines=p.stdout.splitlines();assert len(lines)==len(jobs);out={}
    for (r,d,i,j,k),line in zip(jobs,lines):
        poly,M,T=json.loads(line);key=min(tuple(s**h*z for h,z in enumerate(v)) for v in [poly,poly[::-1]] for s in (-1,1))
        out.setdefault(key,dict(abc=abc,group=r,squarefree=d,order=[i,j,k],quartic=poly,reduce=M,conic=T))
    return sorted(out.values(),key=lambda z:max(map(abs,z['quartic'])))

def run(idx,heights):
    abc=data_index()[idx]['abc']
    r=rank_record(idx,abc)
    sel,S,old,ds=classes(abc,r['reduced']);print('DESCENT',idx,abc,r['upper'],sel['upper'],len(ds),flush=True)
    cs=charts(abc,S[1:],ds);print('CHARTS',idx,len(cs),flush=True)
    for h in heights:
        for c in cs:
            R=c['quartic'];pts=[]
            if R[-1]>=0 and isqrt(R[-1])**2==R[-1]:pts.append([1,0])
            s=f'v=hyperellratpoints(Polrev({R}),{h},1);if(#v,print([numerator(v[1][1]),denominator(v[1][1])]),print([]));\n'
            proc=subprocess.run([str(gp),'-fq','-s','32000000'],input=s,text=True,capture_output=True,check=True)
            assert not proc.stderr.strip(),proc.stderr[:200];hit=json.loads(proc.stdout)
            if hit:pts.append(hit)
            for uv in pts:
                xy=verify(c,*uv)
                if not xy:continue
                X,Y=map(lambda v:prod(abc)*Fraction(v),xy)
                order=known_classes(sel['roots'],S,r['reduced']+[[str(X),str(Y)]])
                assert len(order)==2*len(old)
                rec=dict(index=idx,abc=abc,selmer=sel,chart=c,height=h,chart_point=uv,point=[str(X),str(Y)],independent_size_before=len(old),independent_size_after=len(order),original_rank_record=r)
                print('NEW',json.dumps(rec,separators=(',',':')),flush=True)
                (root/f'wide-cover-found-{idx}.json').write_text(json.dumps(rec,separators=(',',':'))+'\n')
                return
        print('COMPLETE',idx,h,len(cs),flush=True)

if __name__=='__main__':run(int(sys.argv[1]),list(map(int,sys.argv[2:])))
