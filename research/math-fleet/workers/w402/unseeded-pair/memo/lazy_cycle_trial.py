from pathlib import Path
import itertools,json,subprocess,time,hashlib
root=Path(__file__).resolve().parent
solver=Path('toolchain/lean-4.33.1-linux/bin/cadical').resolve()
n=21
edges=list(itertools.combinations(range(n),2))
number={edge:i+1 for i,edge in enumerate(edges)}
def eid(a,b):return number[tuple(sorted((a,b)))]
clauses=[]
for v in range(n):
    row=[eid(v,w) for w in range(n) if w!=v]
    if v<2:
        clauses.extend([[x for x in row if x!=skip] for skip in row])
        clauses.extend([[-x for x in triple] for triple in itertools.combinations(row,3)])
    else:
        for selected in itertools.combinations(row,2):
            clauses.append([-x for x in selected]+[x for x in row if x not in selected])
        for selected in row:
            clauses.append([-selected]+[x for x in row if x!=selected])
clauses += [[eid(0,2)],[eid(0,3)],[-eid(0,1)]]
for a,b,c,d in itertools.combinations(range(n),4):
    for order in [(a,b,c,d),(a,b,d,c),(a,c,b,d)]:
        clauses.append([-eid(order[i],order[(i+1)%4]) for i in range(4)])
known=set(map(lambda x:tuple(sorted(x)),clauses))
def cycles(graph,length,budget):
    found=[]
    def walk(path,seen):
        if len(found)>=budget:return
        if len(path)==length:
            if path[0] in graph[path[-1]] and path[1]<path[-1]:
                found.append([-eid(path[i],path[(i+1)%length]) for i in range(length)])
            return
        for y in graph[path[-1]]:
            if y>path[0] and y not in seen:
                walk(path+[y],seen|{y})
                if len(found)>=budget:return
    for start in range(n):
        walk([start],{start})
        if len(found)>=budget:break
    return found
records=[]
started=time.monotonic()
for iteration in range(300):
    if time.monotonic()-started>180:break
    cnf=root/'current.cnf'
    cnf.write_text(f'p cnf {len(edges)} {len(clauses)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in clauses))
    command=[str(solver),'-q','--no-elim','--no-block',str(cnf)]
    try:
        proc=subprocess.run(command,capture_output=True,timeout=35)
    except subprocess.TimeoutExpired as exc:
        records.append(dict(iteration=iteration,clauses=len(clauses),exit=124,seconds=time.monotonic()-started))
        break
    (root/'last.stdout').write_bytes(proc.stdout)
    (root/'last.stderr').write_bytes(proc.stderr)
    record=dict(iteration=iteration,clauses=len(clauses),exit=proc.returncode,seconds=round(time.monotonic()-started,3))
    if proc.returncode!=10:
        records.append(record);print(json.dumps(record),flush=True);break
    model={int(x) for line in proc.stdout.decode().splitlines() if line.startswith('v ') for x in line.split()[1:] if int(x)>0}
    graph=[set() for _ in range(n)]
    for (a,b),index in number.items():
        if index in model:graph[a].add(b);graph[b].add(a)
    assert all(len(graph[i])==2 if i<2 else len(graph[i])==0 or len(graph[i])>=3 for i in range(n))
    new=cycles(graph,8,400)
    if not new:new=cycles(graph,16,400)
    record.update(edges=len(model),active=sum(bool(x) for x in graph),violations=len(new))
    if not new:
        (root/'model.json').write_text(json.dumps([sorted(x) for x in graph]))
        records.append(record);print(json.dumps(record),flush=True);break
    for clause in new:
        key=tuple(sorted(clause));assert key not in known
        known.add(key);clauses.append(clause)
    records.append(record)
    if iteration%10==0:print(json.dumps(record),flush=True)
result=dict(source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),seconds=round(time.monotonic()-started,3),records=records)
(root/'result.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(dict(rounds=len(records),last=records[-1] if records else None,seconds=result['seconds'])),flush=True)
