from pathlib import Path
import hashlib, json, math, os, random, subprocess, sys
import gmpy2

folder=Path(__file__).resolve().parent
out=Path("result").resolve()
out.mkdir(exist_ok=True)
source=os.environ["SOURCE_PIN"]
assert subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip()==source
phase=sys.argv[1]
h=int(sys.argv[2])
i0,i1,j0,j1={3:(45,441,55,381),11:(450,881,390,721),27:(900,1351,750,1121)}[h]
record=json.loads((folder/"prime-square-root.json").read_text())
m=int(record["n"])
def readfib(k):
    if not k: return (0,1)
    a,b=readfib(k//2)
    c,d=a*(2*b-a),a*a+b*b
    return (d,c+d) if k%2 else (c,d)
def write(name,obj): (out/name).write_text(json.dumps(obj,indent=2)+"\n")
path=out/f"candidate-{h}.json"
if phase=="search":
    column=list(range(j0,j1)); row=list(range(i0,i1))
    f={i:readfib(i)[0] for i in row+column}
    primes=[i for i in range(2,8000) if all(i%q for q in range(2,math.isqrt(i)+1))]
    wheel=math.prod(primes)
    pairs=[(i,j) for i in row for j in column if (f[i]+f[j]**2)%2]
    random.Random(829334+h).shuffle(pairs)
    checked=0
    for index,(i,j) in enumerate(pairs):
        v=m*m+h-f[i]-f[j]**2
        if v<3 or math.gcd(v,wheel)!=1: continue
        checked+=1
        if gmpy2.is_prime(v,25):
            info={"source":source,"h":h,"s":i,"t":j,"p":str(v),"m":str(m),"tested_after_wheel":checked,"positions":index+1,"status":"screened, awaiting positive proof"}
            write(path.name,info)
            print("SCREENED",h,i,j,len(str(v)),"digits",flush=True)
            break
    assert path.exists(),"searched assigned coordinate rectangle without a candidate"
    sys.exit(0)
info=json.loads(path.read_text()); n=int(info["p"])
assert info["source"]==source and info["m"]==str(m) and info["h"]==h
i=info["s"];j=info["t"];u=readfib(i)[0]+readfib(j)[0]**2
assert i0<=i<i1 and j0<=j<j1 and u>=9000 and n%2 and (readfib(i)[0]%2 or readfib(j)[0]%2) and n+u==m*m+h
partial=out/f"partial-{h}.gp"; full=out/f"full-{h}.gp"
def gp(program, sentinel, seconds):
    args=["gp","-fq","-s","1536M"]
    run=subprocess.run(args,input=program+"\n",text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=seconds)
    (out/f"{phase}-{sentinel}-{h}.log").write_text(run.stdout)
    assert run.returncode==0 and sentinel in run.stdout.splitlines(),(run.returncode,run.stdout[-4000:])
    return args
if phase=="partial":
    bound=n.bit_length()*3//4
    gp(f'c=primecert({n},0,{bound});if(type(c)!="t_VEC" || c[1][1]!={n},error("target mismatch"));write("{partial}",c);print("PARTIAL_SAVED");quit',"PARTIAL_SAVED",8000)
    print("PARTIAL_CERTIFICATE",h,hashlib.sha256(partial.read_bytes()).hexdigest(),flush=True)
elif phase=="finish":
    gp(f'c=primecert(read("{partial}"));if(type(c)!="t_VEC" || c[1][1]!={n} || !primecertisvalid(c),error("invalid target"));write("{full}",c);print("FULL_CERTIFIED");quit',"FULL_CERTIFIED",11300)
    gp(f'c=read("{full}");if(type(c)!="t_VEC" || c[1][1]!={n} || !primecertisvalid(c),error("reread failure"));print("INDEPENDENT_REPLAY");quit',"INDEPENDENT_REPLAY",1200)
    info.update({"status":"proved prime with independent certificate replay","cert_sha256":hashlib.sha256(full.read_bytes()).hexdigest(),"pari":subprocess.run(["gp","--version"],text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,check=True).stdout.strip(),"exit":0})
    write(f"verified-{h}.json",info)
    print("ORIGINAL_PRIME_VERIFIED",h,i,j,n,flush=True)
else:
    raise ValueError(phase)
