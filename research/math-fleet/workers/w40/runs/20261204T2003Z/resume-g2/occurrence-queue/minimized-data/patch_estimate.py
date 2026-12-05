"""Price exact acyclic conditional enumerative subset ranks after each frequency partition."""
from pathlib import Path
from math import comb,log
from functools import lru_cache
import sys,os,json,time
here=Path(__file__).resolve().parent;sys.path.insert(0,str(here.parent.parent/'reflection-program'))
from bundle import groups,indices,delta_page
from collections import Counter
@lru_cache(None)
def bits(n,k):return (comb(n,k)-1).bit_length()
def gamma(n):return 2*n.bit_length()-1

def configure(mins,active,weight,k,strata,cap=3):
    rows=[(i,sum(1<<x for x in mins[i]),weight[i],None) for i in active];bases,gid=groups(rows,k)
    gmap={active[j]:z for j,z in gid.items()};gs=[];allplan={};basebytes=0;bb=0
    for g in range(k):
        js=[i for i in active if gmap[i]==g];freq=Counter(x for j in js for x in mins[j]);bnd=max(1,max(freq.values()).bit_length())
        parts=[[] for _ in range(strata)]
        for x in sorted(freq):parts[min(strata-1,(freq[x].bit_length()-1)*strata//bnd)].append(x)
        parts=[p for p in parts if p];gs.append(parts)
        for p in parts:
            z=[delta_page(p[i:i+32]) for i in range(0,len(p),32)];basebytes+=sum(len(hex(w))+1 for w in z)+40
        ranks=[{x:i for i,x in enumerate(p)} for p in parts]
        masks={}
        allm={}
        for j in js:
            m=[0]*len(parts)
            for n,ix in enumerate(ranks):
                m[n]=sum(1<<ix[x] for x in mins[j] if x in ix)
            masks[j]=m;allm[j]=sum(1<<x for x in mins[j])
        preds=[];depth={}
        # Small sets can reference a larger dictionary; root candidates are assigned first.
        for i in sorted(js,key=lambda j:(-len(mins[j]),j)):
            curr=masks[i];base=[bits(len(p),b.bit_count())+gamma(b.bit_count()+1) for p,b in zip(parts,curr)]
            best=(sum(base)+1,None,[0]*len(parts))
            near=sorted((j for j in preds if depth[j]<cap),key=lambda j:(allm[j]&allm[i]).bit_count()/(allm[j]|allm[i]).bit_count(),reverse=True)[:10]
            for j in near:
                cost=12;methods=[]
                for p,a,b,basecost in zip(parts,curr,masks[j],base):
                    na=a.bit_count();nb=b.bit_count();both=(a&b).bit_count()
                    remove=nb-both;add=na-both
                    patch=bits(nb,remove)+bits(len(p)-nb,add)+gamma(remove+1)+gamma(add+1)
                    if patch<basecost:methods.append(1);cost+=1+patch
                    else:methods.append(0);cost+=1+basecost
                if cost<best[0]:best=(cost,j,methods)
            bb+=best[0];depth[i]=0 if best[1] is None else depth[best[1]]+1;preds.append(i);allplan[i]=dict(g=g,parent=best[1],mode=best[2])
    return dict(sum_rank_bits=bb,group_bytes=basebytes,payload_approx=round(bb/4+basebytes+3*len(active)),patched=sum(a['parent'] is not None for a in allplan.values())),gs,allplan

if __name__=='__main__':
    mini,trees,unit,known,out=map(Path,sys.argv[1:]);ms=[tuple(map(int,x.split())) for x in mini.read_text().splitlines()];ts=[len(x.split())-4 for x in trees.read_text().splitlines()];closed=[x.split()[2]=='closed' for x in unit.read_text().splitlines()];ex={x['i'] for x in json.loads(known.read_bytes())};rr=[]
    for nc in [988,852]:
        active=[i for i in range(1899) if not closed[i] and (nc==988 or i not in ex)]
        for k in [1,2,4]:
            for s in [4,8,12]:
                q,_,_=configure(ms,active,ts,k,s);q.update(groups=k,strata=s,cases=nc);rr.append(q);print(nc,k,s,q['payload_approx'],q['patched'],flush=True)
    out.write_text(json.dumps(rr,indent=2)+'\n')
