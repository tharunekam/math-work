"""Extract forward-only plane-equality obstructions for the first two new pencil roots."""
from array import array
from itertools import combinations
import hashlib,json,sys
from pathlib import Path
W=Path(sys.argv[1]);out=Path(sys.argv[2]);N=2187
def add(x,y):return sum((x//3**i+y//3**i)%3*3**i for i in range(7))
def sub(x,y):return add(x,add(y,y))
def axis(x,y):
    d=sub(x,y);return min(d,add(d,d))
fl=(W/'physical-6118.bin').read_bytes();ids=array('I');ids.frombytes((W/'export.groups').read_bytes())
assert hashlib.sha256(fl).hexdigest()=='6118b3248ead3ff9804931b764cefa738409f2d417ba3339c8508da0816971ea'
assert hashlib.sha256(ids.tobytes()).hexdigest()=='ddfe403b4d391148c762bff80bbf104763f29bb373b1ca7c0f6cd0f404781a93'
original=dict(tuple(map(int,x.split())) for x in (W/'native-initial.txt').read_text().splitlines())
pack=json.loads((W/'000-012.json').read_text());results=[]
for row in pack['rows']:
    if row.get('open'):continue
    t=row['assumption'][1];w=row['translated_planes'];f,g,s=w['left'],w['right'],w['translation'];steps=row['steps']
    assert w['contradiction']==['outside-right',0]
    geom_c=g*N+sub(0,s)
    support={geom_c,f*N}
    support.update(a*N+j for a,x,y,z,d,v in steps for j in (x,y,z))
    support.update(a*N+x for p in w['shared'] for a,x in ((f,p),(g,sub(p,s))))
    present={ids[c] for c in support}
    bases=[{},{}]
    for c in sorted(support):
        if fl[c]:bases[fl[c]-1].setdefault(ids[c],c)
    for c,flag in enumerate(fl):
        if flag and ids[c] in present:bases[flag-1].setdefault(ids[c],c)
    variations=[]
    for u,v in combinations(w['shared'],2):
        for h in w['shared']:
            if h in {u,v}:continue
            d,actual=axis(u,v),add(u,add(v,h))
            if d not in original or original[d]==actual:continue
            needed=[f*N+x for x in (u,v,h,0)]+[g*N+sub(x,s) for x in (u,v,h)]
            def prove(ix,chosen):
                live=set(chosen);traces=[[],[]]
                for stage in (0,1):
                    if stage:
                        if not all(ids[c] in live for c in needed):return None
                        live.add(ids[geom_c])
                    while True:
                        if stage and (end:=live&set(bases[1])):
                            return traces,min(end)
                        if not stage and all(ids[c] in live for c in needed):break
                        old=len(live)
                        for i in ix:
                            a,x,y,z,_,value=steps[i]
                            anchor,b,c=[ids[a*N+j] for j in (x,y,z)]
                            if anchor not in live or (b in live)==(c in live):continue
                            if c in live:y,z=z,y;b,c=c,b
                            live.add(c);traces[stage].append([a,x,y,z,axis(x,y),value])
                        if len(live)==old:break
                return None
            seeds=sorted(bases[0])
            for k in range(len(steps)+1):
                parts=[p for p in combinations(range(len(steps)),k) if prove(p,seeds)]
                if parts:break
            assert parts
            for ix in parts:
                local=seeds[:]
                for key in seeds:
                    trial=[j for j in local if j!=key]
                    if prove(ix,trial):local=trial
                (a,b),end=prove(ix,local)
                positives=sorted(bases[0][k] for k in local);exterior=bases[1][end]
                used=set(needed+[geom_c,exterior]+positives)
                used.update(a*N+i for a,x,y,z,d,v in a+b for i in (x,y,z))
                rec={'total':t,'left':f,'right':g,'translation':s,'shared':[u,v,h],
                     'right_points':[sub(x,s) for x in (u,v,h,0)],
                     'original_noncollinear':[d,original[d],actual],
                     'pre_joins':a,'post_joins':b,'required':needed,'inferred_by_plane':geom_c,
                     'initial':positives,'exterior':exterior,'keys':{str(k):ids[k] for k in sorted(used)}}
                variations.append(((len(a)+len(b),len(local),len(used),u,v,h),rec))
    rank,rec=min(variations,key=lambda x:x[0]);results.append(rec)
out.write_text(json.dumps({'signed':original,'rows':results},separators=(',',':'))+'\n')
