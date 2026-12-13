import json, subprocess, itertools
from independent_replay import C,mul,plus,dist,palette
from pathlib import Path

def run(case):
    name,slots,factors,signs,n,heuristic,*_=case
    g=(1,0)
    for x in factors:g=mul(g,x)
    h=(g[0],-g[1]);D=slots[-1]
    def power(z,k):
        a=(1,0)
        for _ in range(k):a=mul(a,z)
        return a
    t=power(g,D);U=[];seen=set()
    for word in itertools.product(C[name],repeat=len(slots)-1):
        r=(0,0)
        for j,d in zip(slots[:-1],word):r=plus(r,mul(d,mul(power(g,j),power(h,D-j))))
        if r not in seen:seen.add(r);U.append(r)
    V=[plus(u,t) for u in U];assert len(U)==n and len(set(U+V))==2*n
    ids={}
    def label(x):return ids.setdefault(x,len(ids))
    anchor=label(dist(U[0],V[0]));edges=[]
    for i,j in itertools.combinations(range(n),2):edges.append([label(dist(U[i],U[j])),label(dist(V[i],U[j])),label(dist(U[i],V[j]))])
    data=f'{n} {len(ids)} {anchor}\n'+''.join(' '.join(map(str,e))+'\n' for e in edges)
    k,ties,examined,sign=subprocess.check_output(['./exact-cut'],input=data,text=True).split()
    A=[v if s=='1' else u for u,v,s in zip(U,V,sign)];B=[u if s=='1' else v for u,v,s in zip(U,V,sign)]
    stats=palette(A,B);assert stats[0]==int(k)<=heuristic
    return dict(name=name,n=n,slots=slots,heuristic=heuristic,minimum=int(k),complement_reduced_minimizers=int(ties),examined=int(examined),signs=sign,actual_stats=stats)
if __name__=='__main__':
    result=[run(c) for c in json.loads(Path('paired-input.json').read_text()) if c[4]<=25]
    print(json.dumps(result,separators=(',',':')))
