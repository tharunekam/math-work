"""Run one prime-3/5 case as exact, independently resumable prime-7 cases."""
from hashlib import sha256
from pathlib import Path
import json
import subprocess
import sys

def read_matrix(raw):
    it=iter(raw.decode().splitlines())
    n,f,nrows=map(int,next(it).split());rows={}
    for _ in range(nrows):
        p,count=map(int,next(it).split())
        groups=[]
        for _ in range(count):
            size,*ids=map(int,next(it).split())
            assert size==len(ids) and size>f and len(set(ids))==size
            groups.append(ids)
        assert p not in rows
        rows[p]=groups
    assert not list(it)
    return n,f,rows

def materialize(n,f,rows,choices):
    removed=set()
    for p,i in choices.items():
        if i < 0:continue
        removed.update(rows[p][i])
    remap={}
    for i in range(n):
        if i not in removed:remap[i]=len(remap)
    output=[]
    retained=0
    for p,cs in rows.items():
        if p in choices:continue
        gs=[[remap[i] for i in g if i in remap] for g in cs]
        gs=sorted((g for g in gs if len(g)>f),key=lambda g:-len(g))
        if not gs:continue
        output.append(f"{p} {len(gs)}")
        output.extend(' '.join(map(str,[len(g),*g])) for g in gs)
        retained+=1
    return ('\n'.join([f"{len(remap)} {f} {retained}",*output])+'\n').encode()

def main(binary,source,p,k,t,v,out,work):
    raw=source.read_bytes(); digest=sha256(raw).hexdigest()
    n,f,rows=read_matrix(raw)
    assert all(len(rows[q])==q for q in [3,5,7])
    dst=out/f'{p}_{t}_{v}.json'
    work.mkdir(parents=True,exist_ok=True);out.mkdir(parents=True,exist_ok=True)
    variants=[]
    for seven in [-1,*range(len(rows[7]))]:
        path=work/f'{p}_{k}_{t}_{v}_{seven}.json'
        if path.exists():
            row=json.loads(path.read_text())
            assert row['matrix_sha256']==digest
        else:
            fixed={3:t,5:v,7:seven}
            reduced=k-sum(i!=-1 for i in fixed.values())
            assert reduced>=0
            data=materialize(n,f,rows,fixed)
            text=subprocess.check_output([str(binary),str(reduced),'-2','-2'],input=data).decode()
            budget,a,b,feasible,nodes,cuts=map(int,text.split());assert (budget,a,b)==(reduced,-2,-2)
            row=dict(parity=p,budget=k,three=t,five=v,seven=seven,reduced_budget=reduced,
                     matrix_sha256=digest,reduced_matrix_sha256=sha256(data).hexdigest(),
                     feasible=bool(feasible),nodes=nodes,cuts=cuts)
            tmp=path.with_suffix('.tmp');tmp.write_text(json.dumps(row)+'\n');tmp.replace(path)
        variants.append(row)
        print(p,t,v,seven,row['feasible'],row['nodes'],flush=True)
        if row['feasible']:break
    result=dict(parity=p,budget=k,three=t,five=v,feasible=any(x['feasible'] for x in variants),
                nodes=sum(x['nodes'] for x in variants),cuts=sum(x['cuts'] for x in variants),
                seven_partitions=variants)
    tmp=dst.with_suffix('.seven.tmp');tmp.write_text(json.dumps(result)+'\n');tmp.replace(dst)
if __name__=="__main__":
    binary,source,p,k,t,v,out,work=sys.argv[1:]
    main(Path(binary),Path(source),int(p),int(k),int(t),int(v),Path(out),Path(work))
