"""Build and independently replay a CaDiCaL RUP certificate from the exact board path."""
from pathlib import Path
import argparse, json, hashlib, subprocess
def build(case, paths, out, cadical):
    pins=[[118,True],[217,True]]+[[k,False] for k in range(108,118)]+paths[str(case)]
    fixed=dict(pins)
    fresh={}; bases=[]
    for red,n in [(True,15),(False,3)]:
        for d in range(1,218):
            for a in range(218-(n-1)*d):
                xs=tuple(a+j*d for j in range(n))
                if any(x in fixed and fixed[x]==red for x in xs):continue
                c=tuple((x+1)*(1 if red else -1) for x in xs if x not in fixed)
                if c not in fresh:
                    fresh[c]=len(bases)+1
                    bases.append((red,a,d,c))
    cnf=out/f'input-{case}.cnf'; trace=out/f'trace-{case}.lrat'
    cnf.write_text(f'p cnf 218 {len(bases)}\n'+''.join(' '.join(map(str,c))+' 0\n' for r,a,d,c in bases))
    log=out/f'solver-{case}.log'
    with log.open('w') as f:
        run=subprocess.run([cadical,'--lrat','--no-binary','--plain',str(cnf),str(trace)],stdout=f,stderr=subprocess.STDOUT)
    if run.returncode!=20:raise ValueError(('not UNSAT',run.returncode))
    learned={}; last=None
    for line in trace.read_text().splitlines():
        row=line.split()
        if len(row)<2 or row[1]=='d':continue
        seq=int(row[0]);v=list(map(int,row[1:]));end=v.index(0);cl=v[:end];hs=v[end+1:-1]
        if any(x<=0 for x in hs):raise ValueError('RAT pivot or broken trace')
        learned[seq]=(cl,hs)
        if not cl:last=seq;break
    if last is None:raise ValueError('no empty clause')
    needed={last}; queue=[last]
    while queue:
        p=queue.pop()
        if p<=len(bases):continue
        for h in learned[p][1]:
            if h not in needed:needed.add(h);queue.append(h)
    ordered=sorted(needed);ren={x:j for j,x in enumerate(ordered)}
    usedbase=[bases[x-1] for x in ordered if x<=len(bases)]
    clauses=[b[3] for b in usedbase];steps=[]
    for idx in (k for k in ordered if k>len(bases)):
        cl,hs=learned[idx];value={abs(l):l<0 for l in cl};unit=[];con=None
        for h in hs:
            prev=clauses[ren[h]]
            if any(value.get(abs(l))==(l>0) for l in prev):continue
            free=[l for l in prev if abs(l) not in value]
            if not free:con=ren[h];break
            if len(free)!=1:raise ValueError(('not unit',idx,h,free))
            l=free[0];value[abs(l)]=l>0;unit.append([ren[h],l])
        if con is None:raise ValueError(('no supplied conflict hint',idx))
        steps.append([cl,unit,con]);clauses.append(cl)
    assert steps[-1][0]==[]
    data={'case':case,'pins':pins,'rows':[[red,a,d] for red,a,d,c in usedbase],'entries':steps}
    receipt={'case':case,'raw_paths_sha256':hashlib.sha256(json.dumps(pins,separators=(',',':')).encode()).hexdigest(),
             'cnf_sha256':hashlib.sha256(cnf.read_bytes()).hexdigest(),'trace_sha256':hashlib.sha256(trace.read_bytes()).hexdigest(),'native_unsat_exit':run.returncode,
             'total_original':len(bases),'used_original':len(usedbase),'used_entries':len(steps),'used_units':sum(len(h) for c,h,k in steps)}
    (out/f'RUP-{case}.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
    (out/f'RUP-{case}-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(receipt,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('paths',type=Path);p.add_argument('out',type=Path);p.add_argument('cadical');p.add_argument('cases',type=int,nargs='+');a=p.parse_args();a.out.mkdir(exist_ok=True)
    paths=json.loads(a.paths.read_bytes())
    for case in a.cases:build(case,paths,a.out,a.cadical)
