"""Certify a specific CRT candidate with two independent PARI/GP processes."""
import base64, gzip, hashlib, json, math, subprocess, sys, tempfile
from pathlib import Path

packet, out = [Path(a).resolve() for a in sys.argv[1:]]
out.mkdir(parents=True, exist_ok=True)
def read(path):
    return json.loads(path.read_bytes())
record = read(packet / "finite-height.json")
N = int(record["census"]["target_decimal"])
test = record["probe"]
s, t, p = test["s"], test["t"], int(test["residual_decimal"])
assert (s,t)==(4567,1) and p.bit_length()==5432 and p%2==1 and p>2
assert 2<=s<=N+1 and 1<=t<=N
a,b=0,1
for i in range(s):
    a,b=b,a+b
assert p+a+math.comb(2*t,t)//(t+1)==N
old=read(packet.parent/"weighted-joint-55.json")
mid=read(packet.parent/"lifted-347/certificate.json")
new=read(packet/"certificate.json")
cs=[(2,1)]+[(int(q),v) for q,v in old.items()]
cs.extend((v["p"],v["residue"]) for g in mid["groups"] for v in g["assignments"])
cs.extend((int(v["p"]),int(v["r"])) for v in new["additions"])
assert len(cs)==len(set(q for q,v in cs))==356
assert 0<N<math.prod(q for q,v in cs) and all(N%q==v for q,v in cs)
cmd=["gp","-q","-f","-s","128M"]
def run(work, name, instructions, expected, timeout):
    script="default(parisizemax,2000000000);\n"+"n="+str(p)+";\n"+instructions+"\nquit\n"
    r=subprocess.run(cmd,input=script,cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=timeout)
    (out/(name+".log")).write_text(r.stdout)
    print(r.stdout[-8000:],flush=True)
    if r.returncode!=0 or expected not in r.stdout.splitlines():
        raise SystemExit(name+" did not verify: "+str(r.returncode))
    return r.returncode
with tempfile.TemporaryDirectory() as tmp:
    create='c=primecert(n);\nif(type(c)=="t_VEC" && #c>0 && c[1][1]==n, write("certificate.gp",c);print("ECPP_CREATED"));'
    verify='c=read("certificate.gp");\nif(type(c)=="t_VEC" && #c>0 && c[1][1]==n && primecertisvalid(c),print("ECPP_VERIFIED"));'
    rc1=run(tmp,"construct",create,"ECPP_CREATED",65*60)
    rc2=run(tmp,"validate",verify,"ECPP_VERIFIED",10*60)
    raw=(Path(tmp)/"certificate.gp").read_bytes()
compressed=gzip.compress(raw,mtime=0)
(out/"certificate.gp.gz").write_bytes(compressed)
version=subprocess.run(["gp","--version"],text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,check=True).stdout.strip()
rec=dict(status="prime_representation_certified_at_one_input",target_decimal=str(N),s=s,t=t,prime_decimal=str(p),
         compiler=version,commands=[cmd,cmd],exit_codes=[rc1,rc2],certificate_sha256=hashlib.sha256(raw).hexdigest(),
         compressed_sha256=hashlib.sha256(compressed).hexdigest(),raw_bytes=len(raw),compressed_bytes=len(compressed),
         root_proved=False,lean_checked=False)
(out/"receipt.json").write_text(json.dumps(rec,indent=2)+"\n")
print("ECPP_RECEIPT="+json.dumps(rec),flush=True)
payload=base64.b64encode(compressed).decode("ascii")
for i in range(0,len(payload),3000):
    print(f"ECPP_CERT[{i//3000}]="+payload[i:i+3000],flush=True)
