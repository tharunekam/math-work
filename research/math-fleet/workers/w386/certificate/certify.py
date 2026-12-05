"""Replay every relevant ordered resolution hint and emit the final ancestry in ASCII LRAT."""
from central_search import HERE, ROOT, PARENT, formula, solver
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time


def replay(claim, hints, clauses):
    causes = dict.fromkeys(claim, 0)
    dependencies = {}
    for ref in hints:
        clause = clauses[ref]
        if any(-v in causes for v in clause):
            continue
        unassigned = [v for v in clause if v not in causes]
        if len(unassigned) > 1:
            raise ValueError(('nonunit',ref,unassigned))
        dependencies[ref] = {causes[v] for v in clause if causes.get(v,0)>0}
        if not unassigned:
            break
        causes[-unassigned[0]]=ref
    else:
        raise ValueError('no conflict')
    todo=[ref]; retained=set()
    while todo:
        j=todo.pop()
        if j not in retained:
            retained.add(j);todo.extend(dependencies[j])
    return tuple(i for i in dependencies if i in retained)


def main():
    units,variables,rows,data=formula(PARENT,2)
    cmd=[solver(),'--quiet','--plain','--stabilizeonly','--no-chrono','--lrat','--no-binary','-','-']
    proc=subprocess.Popen(cmd,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    start=time.monotonic(); clauses={i:c for i,(_,c) in enumerate(rows,1)};steps={};base=len(rows);final=None; rawHash=hashlib.sha256();last=base
    def feed():
        with proc.stdin as out:out.write(data)
    with ThreadPoolExecutor(1) as pool:
        writer=pool.submit(feed)
        for ln in proc.stdout:
            rawHash.update(ln);w=ln.split()
            if len(w)<3 or not w[0].isdigit() or w[1]==b'd': continue
            ns=list(map(int,w));i=ns[0];z=ns.index(0,1);c=tuple(ns[1:z]);h=ns[z+1:-1]
            if not (i>last and ns[-1]==0 and all(0<j<i for j in h)): raise ValueError(('non-RUP trace',i,last))
            steps[i]=replay(c,h,clauses);clauses[i]=c;last=i
            if not c:final=i
        writer.result()
    code=proc.wait();assert code==20 and final is not None,(code,proc.stderr.read()[:180])
    needed=set(); todo=[final]
    while todo:
        j=todo.pop()
        if j not in needed:
            needed.add(j)
            if j>base: todo.extend(steps[j])
    path=HERE/'central.trim.lrat.gz';tmp=HERE/'central.trim.lrat.gz.partial';digest=hashlib.sha256();lines=0
    with tmp.open('wb') as handle,gzip.GzipFile(fileobj=handle,mode='wb',mtime=0,filename='') as out:
        for i in sorted(j for j in needed if j>base):
            row=(' '.join(map(str,(i,*clauses[i],0,*steps[i],0)))+'\n').encode();digest.update(row);out.write(row);lines+=1
    with gzip.open(tmp,'rb') as check:
        assert hashlib.file_digest(check,'sha256').hexdigest()==digest.hexdigest()
    os.replace(tmp,path)
    report={'target_parent_blob':PARENT,'unit_signs':units,'variables':len(variables),'clauses':base,'cnf_sha256':hashlib.sha256(data).hexdigest(),'solver_sha256':hashlib.file_digest(open(cmd[0],'rb'),'sha256').hexdigest(),'solver_options':cmd[1:],'exit':code,'raw_stdout_sha256':rawHash.hexdigest(),'all_steps_replayed':len(steps),'used_inputs':len(needed)-lines,'retained_steps':lines,'retained_hints':sum(len(steps[i]) for i in needed if i>base),'retained_literals':sum(len(clauses[i]) for i in needed),'final_empty':final,'raw_export_sha256':digest.hexdigest(),'gzip_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'gzip_bytes':path.stat().st_size,'seconds':round(time.monotonic()-start,2)}
    (HERE/'certificate.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)

if __name__=='__main__':main()
