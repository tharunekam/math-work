import hashlib
import json
import shutil
import subprocess
import time

def check_chunk(name, nodes, declarations, tasks, binary, env, hot, out):
    src=name+'.lean'
    obj=name+'.olean'
    sidecar=out/(name+'.json')
    body='prelude\nimport TinyTree\nnamespace TinyA059958.SearchPartitions\n'+'\n'.join(declarations[i] for i in nodes)+'\nend TinyA059958.SearchPartitions\n'
    source_hash=hashlib.sha256(body.encode()).hexdigest()
    if sidecar.exists() and (out/obj).exists():
        rec=json.loads(sidecar.read_text())
        buf=(out/obj).read_bytes()
        if rec['sourceSHA256']==source_hash and len(buf)>128 and buf.startswith(b'olean'+bytes([2])) and hashlib.sha256(buf).hexdigest()==rec['objectSHA256']:
            if hot != out:
                shutil.copyfile(out/obj,hot/obj)
            return [rec]
    if hot != out:
        (out/src).write_text(body)
    (hot/src).write_text(body)
    cmd=[str(binary),'-j1','-DElab.async=false','-M','1200','-o',obj,src]
    attempts=2 if len(nodes)>1 else 6
    for attempt in range(attempts):
        start=time.monotonic()
        proc=subprocess.run(cmd,cwd=hot,env=env,capture_output=True,text=True)
        elapsed=round(time.monotonic()-start,3)
        if proc.returncode==0:
            buf=(hot/obj).read_bytes()
            if len(buf)<128 or not buf.startswith(b'olean'+bytes([2])):
                raise IOError('invalid Lean object for '+name)
            if hot!=out:
                (out/obj).write_bytes(buf)
            digest=hashlib.sha256(buf).hexdigest()
            assert hashlib.sha256((out/obj).read_bytes()).hexdigest()==digest
            rec={'name':name,'nodes':nodes,'candidateMultiples':sum(tasks[i][3] for i in nodes),'sourceSHA256':source_hash,'objectSHA256':digest,'objectBytes':len(buf),'command':cmd,'workDirectory':str(hot),'elapsedSeconds':elapsed,'stdout':proc.stdout+proc.stderr,'exitCode':0}
            temp=sidecar.with_suffix('.tmp');temp.write_text(json.dumps(rec)+'\n');temp.replace(sidecar)
            print(name,rec['candidateMultiples'],elapsed,flush=True)
            return [rec]
        with (out/'tiny-failures.ndjson').open('a') as f:
            f.write(json.dumps({'name':name,'nodes':nodes,'attempt':attempt+1,'exitCode':proc.returncode,'stdout':proc.stdout+proc.stderr,'elapsedSeconds':elapsed})+'\n')
        if proc.returncode!=-9:
            raise RuntimeError(proc.stdout+proc.stderr)
        time.sleep(3)
    if len(nodes)==1:
        raise RuntimeError('repeated resource interruption on '+name)
    mid=len(nodes)//2
    return check_chunk(name+'A',nodes[:mid],declarations,tasks,binary,env,hot,out)+check_chunk(name+'B',nodes[mid:],declarations,tasks,binary,env,hot,out)

def build_tiny_groups(name,lo,hi,declarations,tasks,binary,env,hot,out):
    chunks=[]
    current=[]
    weight=0
    for i in range(lo,hi):
        if tasks[i][-1] is not None:
            continue
        if current and weight+tasks[i][3]>3700:
            chunks.append(current);current=[];weight=0
        current.append(i);weight+=tasks[i][3]
    if current:
        chunks.append(current)
    results=[]
    for index,nodes in enumerate(chunks):
        results.extend(check_chunk(name+'Tiny'+str(index),nodes,declarations,tasks,binary,env,hot,out))
    return results
