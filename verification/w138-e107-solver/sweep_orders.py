"""Replay every actual batched RUP group using monotone and bidirectional sweeps."""
import gzip,json,sys,tempfile,time
from pathlib import Path
from group_bench import trim_lrat

def batches():
    with tempfile.NamedTemporaryFile() as f:
        f.write(gzip.decompress(Path('verification/w138-e107-solver/direct/best1.lrat.gz').read_bytes()))
        f.flush()
        _,allrows,base,steps=trim_lrat(f.name)
    ids=base+[j for j,c,h in steps]
    pos={x:i for i,x in enumerate(ids)}
    rows=[allrows[i-1][1] for i in base]+[c for j,c,h in steps]
    keys=sorted({abs(z) for c in rows for z in c})
    dense={v:i for i,v in enumerate(keys)}
    rows=[[2*dense[abs(x)]+int(x>0) for x in c] for c in rows]
    proofs=[[pos[i] for i in hints] for j,c,hints in steps]
    return rows,len(base),len(keys)*2,proofs

def step_row(lits,allowed,state):
    whole=allowed
    one=allowed
    for v in lits:
        b=state[v]
        whole,one=whole&b,whole|(one&b)
    if not one:
        return 0
    old=[state[v] for v in lits]
    if len(lits)==1:
        state[lits[0]^1]|=one
    else:
        left=one
        for i,v in enumerate(lits):
            m=left
            for b in old[i+1:]:
                m&=b
            state[v^1]|=m
            left&=old[i]
    return whole

def trial(name,rows,base,V,proofs):
    total=0
    clear=0
    passes=[]
    for first in range(0,len(proofs),128):
        f=base+first
        targets=rows[f:f+128]
        mask=(1<<len(targets))-1
        pool=sorted({j for hh in proofs[first:first+len(targets)] for j in hh})
        st=[0]*V
        for k,c in enumerate(targets):
            for v in c:st[v]|=1<<k
        local=0
        bad=0
        while bad!=mask:
            assert local<100
            if name=='back':
                use=reversed(pool)
            elif name=='flip':
                use=pool if local%2==0 else reversed(pool)
            elif name=='bf':
                use=pool if local%2 else reversed(pool)
            elif name.startswith('geom'):
                mode=int(name[4:])
                new=[j for j in pool if j>=base]; old=[j for j in pool if j<base]
                ls=[old if not (mode&1) else list(reversed(old)),new if not (mode&2) else list(reversed(new))]
                use=ls[0]+ls[1] if not mode&4 else ls[1]+ls[0]
            else:
                use=pool
            local+=1
            for j in use:
                if bad==mask:break
                total+=1
                alive=(mask^bad)&(mask<<max(0,j+1-f))
                if alive:
                    bad|=step_row(rows[j],alive,st)
        clear+=len(targets);passes.append(local)
    return {'strategy':name,'row_visits':total,'passes':sum(passes),'max_passes':max(passes),'closed':clear,'passes_by_group':passes}

def phases(traces,nbins):
    num={};den={}
    for trace in traces:
        for i,j in enumerate(trace):
            num[j]=num.get(j,0)+(2*i+1)*1024//(2*len(trace))
            den[j]=den.get(j,0)+1
    return {j:min(nbins-1,num[j]*nbins//(den[j]*1024)) for j in num}

def try_phase(x,nbins,global_phase,do_reverse=False):
    rows,base,V,traces=x
    allph=phases(traces,nbins)
    visits=visits0=0
    counts=[]
    for t in range(0,len(traces),128):
        a=base+t
        target=rows[a:a+128]
        use_traces=traces[t:t+len(target)]
        ph=allph if global_phase else phases(use_traces,nbins)
        pool=sorted({j for tr in use_traces for j in tr},key=lambda j:(ph[j],-j if do_reverse else j))
        n=len(target);full=(1<<n)-1
        s=[0]*V
        for k,c in enumerate(target):
            for v in c:s[v]|=1<<k
        bad=0;passes=0
        while bad != full:
            assert passes<100;passes+=1
            for j in pool:
                visits+=1
                bad|=step_row(rows[j],(full^bad)&(full<<max(0,j+1-a)),s)
                if bad==full:break
        counts.append(passes)
        visits0+=len(pool)*passes
    return dict(bins=nbins,scope='global' if global_phase else 'per_group',reverse=do_reverse,closed=len(traces),row_visits=visits,row_visits_full_pass=visits0,passes=sum(counts),max=max(counts),passes_by_group=counts)


IFACE = 'Canonical W138 seed 1, replayed Boolean counts, no Lean timing or acceptance inference.'
EXPECTED_ORDERS=[('forward', 1469833, 1346), ('back', 1420551, 1300), ('flip', 2240352, 2020), ('bf', 2201758, 1982), ('geom1', 1482226, 1372), ('geom2', 1458219, 1333), ('geom3', 1458764, 1349), ('geom4', 1437254, 1304), ('geom5', 1445194, 1323), ('geom6', 1425479, 1292), ('geom7', 1420551, 1300)]
EXPECTED_PHASES=[(8, True, False, 1360148, 1230), (8, False, False, 1354585, 1219), (8, True, True, 1364977, 1230), (4, True, True, 1377708, 1245), (16, True, True, 1354942, 1222), (4, False, True, 1371744, 1233)]
if __name__ == '__main__':
    x=batches()
    verdicts=[]
    for name,visits,passes in EXPECTED_ORDERS:
        row=trial(name,*x)
        assert (row['closed'],row['row_visits'],row['passes'])==(9763,visits,passes)
        verdicts.append(row)
    for bins,glob,reverse,visits,passes in EXPECTED_PHASES:
        row=try_phase(x,bins,glob,reverse)
        assert (row['closed'],row['row_visits'],row['passes'])==(9763,visits,passes)
        verdicts.append(row)
    print(json.dumps({'scope':IFACE,'actual_schedules':verdicts},indent=2))
