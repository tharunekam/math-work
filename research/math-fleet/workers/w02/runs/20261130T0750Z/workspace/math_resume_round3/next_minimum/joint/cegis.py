import json,subprocess,sys,time
from pathlib import Path
D=Path(__file__).resolve().parent;sys.path.insert(0,str(D.parent))
from color_w22_pentagons import instance,target
g,original,cs=instance()
probes=[target(g,c) for c in cs]
masks={n for row in (D/'necessary.txt').read_text().splitlines()[1:] for n in map(int,row.split()[1:])}
maximal=[]
for m in sorted(masks,key=int.bit_count,reverse=True):
    if not any(m & ~x==0 for x in maximal):maximal.append(m)
proc=subprocess.Popen([str(D/'.color')],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
def solve(n,es,pres):
    payload=[n,len(es),*(v for e in es for v in e),*pres]
    proc.stdin.write(' '.join(map(str,payload))+'\n');proc.stdin.flush()
    return tuple(map(int,proc.stdout.readline().split()))
def conjunct(chosen):
    n=22;es={(min(u,v),max(u,v)) for u in range(22) for v in g[u]}
    for m in maximal:
        es.update((i,n) for i in range(22) if m>>i&1);n+=1
    for i in chosen:
        s,e,ms=probes[i]; mapping={v:u for u,v in enumerate(ms)}
        for v in range(s):
            if v not in mapping:mapping[v]=n;n+=1
        es.update(tuple(sorted((mapping[u],mapping[v]))) for u,v in e)
    return n,list(es)
base=original
chosen=[]
end=time.monotonic()+65
iterations=[]
try:
    while time.monotonic()<end and len(chosen)<35:
        witnesses=[]; bad=None
        for i,(n,es,ms) in enumerate(probes):
            fixed=[-1]*n
            for v,w in enumerate(ms):fixed[w]=base[v]
            result=solve(n,es,fixed)
            if result[0]!=1:bad=i;break
            colors=result[2:]
            assert len(colors)==n and all(colors[u]!=colors[v] for u,v in es) and [colors[w] for w in ms]==base
            witnesses.append(''.join(map(str,colors)))
        if bad is None:
            (D/'COMMON.json').write_text(json.dumps({'base':base,'extensions':witnesses},separators=(',',':')))
            print('COMMON',base,flush=True);break
        chosen.append(bad)
        print(len(chosen),'failed probe',bad,flush=True)
        n,es=conjunct(chosen)
        result=solve(n,es,[-1]*n)
        iterations.append([bad,result[0],result[1]])
        if result[0]==1 or result[1]==1:base=list(result[2:24]);continue
        print('joint solver status',result[:2],flush=True);break
finally:
    proc.stdin.close();proc.wait()
(D/'RUN.json').write_text(json.dumps({'selected_zero_based_input_cycle_indices':chosen,'iterations':iterations,
 'last_base':base,'has_common_certificate':(D/'COMMON.json').exists(),'virtual_nonrainbow_sets':len(maximal)},indent=2))
