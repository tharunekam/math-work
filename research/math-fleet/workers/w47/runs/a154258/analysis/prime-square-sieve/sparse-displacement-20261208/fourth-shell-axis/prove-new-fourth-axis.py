"""Turn squared-axis screening hits into complete checked 596-digit prime certificates."""
from ast import literal_eval
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import time

base=Path(sys.argv[1]);root=next(r for r in json.loads((base/"proth-simultaneous.json").read_bytes()) if r["B"]==128)
m=int(root["m"]);sq=m*m
assert m==int(root["k"])*2**root["a"]+1 and 0<int(root["k"])<2**root["a"] and pow(root["w"],(m-1)//2,m)==m-1
given=next(r for r in json.loads((base/"prime-residual-candidates.json").read_bytes())["roots"] if r["B"]==128)
prior={int(g["r"]) for g in given["groups"]}
axis=Path(sys.argv[2]);directory=Path(sys.argv[3]);directory.mkdir(exist_ok=True,parents=True)
gp=Path(sys.argv[4]).resolve();data=Path(sys.argv[5]).resolve()
fib=[0,1]
while fib[-1]<=sq:fib.append(fib[-1]+fib[-2])
def text_int(a):
    return [text_int(v) for v in a] if isinstance(a,list) else str(a)
def certify(i,k,d,p):
    assert i>=2 and k>=2 and i!=k and fib[i]%2==fib[k]%2 and fib[i]**2<=2*m
    assert d==fib[k]**2-fib[i]**2 and p==sq-d and p>2 and p%2 and p!=sq
    cmd=[str(gp),"-fq","-s","32M","-D","parisizemax=384M","-D","datadir="+str(data)]
    expr=f'c=primecert({p});if(type(c)=="t_VEC" && primecertisvalid(c),print("PASS");print(c),print("FAIL"));quit\n'
    start=time.monotonic()
    r=subprocess.run(cmd,input=expr.encode(),capture_output=True,check=True,timeout=2400)
    lines=r.stdout.decode().splitlines();assert len(lines)==2 and lines[0]=="PASS",(r.stderr[-500:],r.stdout[-500:])
    steps=literal_eval(lines[1]);assert steps[0][0]==p
    pairs=sum(fib[h]+fib[i]**2<=2*m and (fib[h]%2 or fib[i]%2) for h in range(2,len(fib)))
    rec={"coordinate":"squared","index":i,"alternative":k,"prime":str(p),"displacement":str(d),"eligible_given_indices":pairs,
         "raw_PARIGP_steps":text_int(steps),"raw_generation_and_primecertisvalid_exit":0,"elapsed_seconds":round(time.monotonic()-start,3)}
    path=directory/f"squared-{i:04d}.json";temp=path.with_suffix(".tmp")
    temp.write_text(json.dumps(rec,separators=(",",":"))+"\n");temp.replace(path)
    print(path.name,pairs,len(steps),sha256(path.read_bytes()).hexdigest(),flush=True)
for i in range(2,len(fib)):
    if fib[i]**2>2*m:break
    while True:
        vals={int(x.split()[0]):x.split() for x in axis.read_text().splitlines() if len(x.split())==5}
        if i in vals:break
        time.sleep(3)
    _,k,d,p,_=map(int,vals[i])
    if not k or p in prior or (directory/f"squared-{i:04d}.json").exists():continue
    try:
        certify(i,k,d,p)
    except (subprocess.CalledProcessError,subprocess.TimeoutExpired) as exc:
        with (directory.parent/"B128-new-axis-deferred.txt").open("a") as stream:
            stream.write(f"{i} {k} {type(exc).__name__} {getattr(exc,'returncode',None)}\n")
        continue
    prior.add(p)
