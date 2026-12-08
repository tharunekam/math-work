from pathlib import Path
import json,subprocess,hashlib,shutil,os,sys,time
root=Path('/workspace/scratch/619c7e5ce9e8')
src=root/'w47-kernel/core-shell32-small'
old=root/'w47-kernel/core-shell32'
work=Path('/dev/shm/w47-619c7e5ce9e8-shell32-small')
work.mkdir(exist_ok=True);obj=work/'official-oleans';obj.mkdir(exist_ok=True);logs=src/'logs';logs.mkdir(exist_ok=True)
wrapper=root/'release-e142/official-lean-run'
names=json.loads('["CoreShell32FibData00","CoreShell32FibData01","CoreShell32FibData02","CoreShell32FibData03","CoreShell32FibData04","CoreShell32FibData05","CoreShell32PrimeData00","CoreShell32PrimeData01","CoreShell32PrimeData02","CoreShell32PrimeData03","CoreShell32PrimeData04","CoreShell32PrimeData05","CoreShell32PrimeData06","CoreShell32PrimeData07","CoreShell32PrimeData08","CoreShell32PrimeData09","CoreShell32PrimeData10","CoreShell32PrimeData11"]')+['CoreShell32Base']+['CoreShell32Group'+str(k).zfill(2) for k in range(18)]
if len(sys.argv)>1:names=sys.argv[1:]
if any(n.startswith('CoreShell32Row') for n in names):
    import fcntl
    rowlock=(work/'row.lock').open('a')
    fcntl.flock(rowlock,fcntl.LOCK_EX)
    import re
    expanded=[]
    visiting=set()
    def dependencies(n):
        if n in expanded: return
        if n in visiting: raise ValueError('Cyclic source dependency at '+n)
        visiting.add(n)
        f=src/(n+'.lean')
        for child in re.findall(r'^public import (CoreShell32Row[0-9A-Za-z]+)$',f.read_text(),re.M):
            dependencies(child)
        visiting.remove(n)
        expanded.append(n)
    for n in names: dependencies(n)
    names=expanded
for name in names:
    filename=name+'.lean'
    original=src/filename if (src/filename).is_file() else old/filename
    file=work/filename;shutil.copyfile(original,file)
    out=obj/(name+'.olean');log=logs/(name+'.json');src_hash=hashlib.sha256(file.read_bytes()).hexdigest()
    if out.is_file() and log.is_file():
        try: cooked=json.loads(log.read_bytes())
        except (ValueError,OSError): cooked={}
        if cooked.get('exit')==0 and cooked['source_sha256']==src_hash and cooked['olean_sha256']==hashlib.sha256(out.read_bytes()).hexdigest():continue
    print('checking',name,flush=True)
    args=['bash',str(wrapper),'-DwarningAsError=true','-o',str(out),filename]
    before=time.monotonic()
    p=subprocess.run(args,cwd=work,capture_output=True)
    rec={'file':filename,'source_sha256':src_hash,'command':args,'cwd':str(work),'seconds':time.monotonic()-before,'exit':p.returncode,'stdout':p.stdout.decode(),'stderr':p.stderr.decode()}
    if out.is_file() and p.returncode==0:rec['olean_sha256']=hashlib.sha256(out.read_bytes()).hexdigest()
    log.write_text(json.dumps(rec,indent=2)+'\n')
    print(name,p.returncode,rec['seconds'],rec['stdout'],rec['stderr'],flush=True)
    if p.returncode:sys.exit(p.returncode)
