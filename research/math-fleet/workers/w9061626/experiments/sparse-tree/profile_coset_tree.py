"""Execute all inherited branches using packed coset intersection and one cyclic shift per survivor."""
from collections import Counter
from functools import cache
from itertools import combinations
from math import gcd,prod
from pathlib import Path
import os,hashlib,json,time
os.environ['OWNER36_MASK_TABLE']='inherited-cofactor-rows.tsv.gz'
import inherited_sparse as t
from build_coset_orbit import coset_word, owners, period
stats=Counter();all47=2**47-1
@cache
def geometry(stage,gap,p,offsets):
    us=t.candidates(t.OWNERS[stage:],gap)
    K=prod(t.setup(q,d)[0]for q,d in offsets);tests=[a for q,d in offsets if(a:=t.constraint(p,q,d)[1]) is not None]
    return us,K,tests
def pivot(s,idx,allowed):
    p,x=s[idx];lo=min(a for _,a in s);hi=max(a for _,a in s)
    stage=len(s);us,K,tests=geometry(stage,35-min(x-lo,hi-x),p,tuple((q,x-y)for k,(q,y) in enumerate(s) if k!=idx))
    n=len(us);covered=0;rows=[]
    for k,(q,y) in enumerate(s):
        if k==idx:continue
        g,m,inv=t.setup(q,x-y);norm=t.norm.get((p,m,K//g*inv%m))
        if norm is None:continue
        r,z=norm;rows.append((m,r,z,t.period[p,m]));covered|=t.masks.get((stage,n,p,m,r,0,0,0),0)
    for (m,r,z,T),(mm,rr,zz,U) in combinations(sorted(rows),2):
        covered|=t.masks.get((stage,n,p,m,r,mm,rr,(z-zz)%gcd(T,U)),0)
    rest=((1<<n)-1)^covered;res=0;stats['pivots']+=1
    while rest:
        bit=rest&-rest;rest^=bit;value=K*us[bit.bit_length()-1]
        c=value%47;rs=[]
        for g,m,T,lookup in tests:
            r=lookup[value//g%m]
            if r<0 or any((r-a)%gcd(T,b)for a,b in rs):break
            rs.append((r,T))
        else:
            stats['cofactors_evaluated']+=1
            word=coset_word(p,c,1,0)
            for r,T in rs:
                g=gcd(period[p],T);assert g in (1,2,23,46)
                if g!=1:
                    word&=coset_word(p,c,g,r%g);stats['nontrivial_word_intersections']+=1
            shifted=(word>>(x%47))|(word<<(47-x%47));res|=shifted&allowed
            if res==allowed:stats['saturated_pivots']+=1;break
    return res
start=time.monotonic();vis=t.run(pivot);stats.update(vis)
assert stats['nodes']==116589 and stats['expanded']==2589 and stats['pivots']==134463
out=dict(statistics=dict(stats),mask_words=72,source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),transcript_sha256=hashlib.sha256(t.archive.read_bytes()).hexdigest(),seconds=round(time.monotonic()-start,3));(t.root/'coset-tree-profile.json').write_text(json.dumps(out,indent=2)+'\n');print(out)
