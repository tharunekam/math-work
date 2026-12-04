"""Unconditional physical upper-six catalogue and comparative receipt."""
from functools import lru_cache
from pathlib import Path
import gc,hashlib,json,sys,time,zlib
from budget_cap import run
from budget_patterns import pre,seam

def main():
    archive,out=map(Path,sys.argv[1:3]);initial=time.monotonic();h=16
    d,front,_=run(16,4,True)
    d.unique.clear();d.union_cache.clear();gc.collect()
    paircases=[]
    for wa,eb in ((2,2),(2,3),(3,2),(2,4),(4,2),(3,3)):
        rem=6-wa-eb
        count,seq,keys=seam(d,front[16][wa],front[15][eb],rem)
        cases=list(seq);assert count==len(cases)
        paircases.append((wa,eb,cases))
        print('joins',wa,eb,len(cases),'keys',keys,flush=True)
    @lru_cache(None)
    def paths(j,budget,u,v):
        if j==0:return (((0,0),) if budget==u==v==0 else ())
        ans=set()
        for old in range(budget+1):
            r=front[j-1][old]
            if not r:continue
            for pu,pv,hc,f in pre(d,r,(u,v),budget-old):
                for holeWord,over in paths(j-1,old,pu,pv):
                    ans.add((holeWord|(hc<<((j-1)*h)),over|(f<<(2*(j-1)))))
        return tuple(ans)
    @lru_cache(None)
    def half_holes(code,width,east):
        found=[]
        while code:
            low=code & -code; n=low.bit_length()-1;code-=low
            c,r=divmod(n,16);assert c<width
            found.append((r,32-c if east else c))
        return tuple(found)
    @lru_cache(None)
    def half_over(code,width,east):
        out=0
        for i in range(width):
            z=code>>(2*i)&3;c=32-i if east else i
            out|=(z%2)<<c | (z//2)<<(33+c)
        return out
    profiles={}
    for wa,eb,cases in paircases:
        for u,v,p,q in cases:
            west=paths(16,wa,u,v);east=paths(15,eb,p,q)
            cell16=u|q;cell17=v|p
            seamholes=tuple((r,c) for c,n in ((16,cell16),(17,cell17)) for r in range(16) if not(n>>r&1))
            seamover=sum(((n>>16)&1)<<c | ((n>>17)&1)<<(33+c) for c,n in ((16,cell16),(17,cell17)))
            for wh,wo in west:
                for eh,eo in east:
                    holes=tuple(sorted(half_holes(wh,16,False)+half_holes(eh,15,True)+seamholes))
                    assert len(holes)==6
                    over=half_over(wo,16,False)|half_over(eo,15,True)|seamover
                    profiles.setdefault(holes,set()).add(over)
        print('done stratum',wa,eb,'profiles',len(profiles),'pathmemo',paths.cache_info().currsize,flush=True)
    def reflection(holes):return tuple(sorted((r,32-c) for r,c in holes))
    def mref(n):return sum(((n>>(r*33+c))&1)<<(r*33+32-c) for r in (0,1) for c in range(33))
    receipt=json.loads((archive/'receipt.json').read_bytes());families=[]; export={}
    for case in receipt['cases']:
        label=case['family'];catalog=json.loads((archive/('upper-'+label+'.json')).read_bytes())
        known={tuple(sorted(map(tuple,h))) for h in catalog['profiles']}
        symmetric=known|{reflection(k) for k in known}
        low,high=map(int,label)
        phys={k for k in profiles if sorted((sum(c<16 for _,c in k),sum(c>16 for _,c in k)))==[low,high]}
        assert phys==symmetric,(label,len(phys),len(symmetric))
        masks=set().union(*(profiles[k] for k in known));occ=sum(len(profiles[k]) for k in known)
        byts=''.join(f'{n:017x}\n' for n in sorted(masks)).encode()
        digest=hashlib.sha256(byts).hexdigest()
        assert digest==case['projection']['mask_sha256'] and occ==case['projection']['occurrences']
        physical_union=set().union(*(profiles[k] for k in phys))
        assert physical_union==masks|{mref(x) for x in masks}
        export[label]=dict(normalized=[f'{n:017x}' for n in sorted(masks)],
                           physical=[f'{n:017x}' for n in sorted(physical_union)])
        families.append(dict(family=label,normalized=len(known),physical=len(phys),labels=occ,
                     union=len(masks),digest=digest))
    two_two=[k for k in profiles if sum(c==16 for _,c in k)==2]
    export['two_spine']=[dict(holes=list(k),masks=[f'{n:017x}' for n in sorted(profiles[k])])
                         for k in sorted(two_two)]
    dump=(json.dumps(export,separators=(',',':'))+'\n').encode()
    (out.parent/'weighted-six-masks.json.zlib').write_bytes(zlib.compress(dump,9))
    allout=[dict(holes=list(k),masks=[f'{n:017x}' for n in sorted(v)]) for k,v in sorted(profiles.items())]
    allbytes=(json.dumps(allout,separators=(',',':'))+'\n').encode()
    (out.parent/'weighted-six-profiles.json.zlib').write_bytes(zlib.compress(allbytes,9))
    allrows=[dict(holes=list(k),members=len(v),hash=hashlib.sha256(b''.join(n.to_bytes(9,'big') for n in sorted(v))).hexdigest())
             for k,v in sorted(profiles.items())]
    enc=(json.dumps(allrows,separators=(',',':'))+'\n').encode()
    results=dict(mask_export_sha256=hashlib.sha256(dump).hexdigest(),profile_export_sha256=hashlib.sha256(allbytes).hexdigest(),caps=len(profiles),labelled=sum(map(len,profiles.values())),two_spine_patterns=len(two_two),
                 two_spine_labelled=sum(len(profiles[k]) for k in two_two),families=families,
                 profile_index_sha256=hashlib.sha256(enc).hexdigest(),half_history_states=paths.cache_info().currsize,
                 endpoint_pairs=[(a,b,len(v)) for a,b,v in paircases],seconds=time.monotonic()-initial)
    out.write_text(json.dumps(results,indent=2)+'\n');print(json.dumps(results))

if __name__=='__main__':main()
