"""Check the complete original-source A262982 shift join in stock Lean 4.33.1."""
import argparse, hashlib, json, pathlib, re, subprocess, time

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("--lean",required=True,type=pathlib.Path)
parser.add_argument("--source",required=True,type=pathlib.Path)
parser.add_argument("--receipt",required=True,type=pathlib.Path)
args=parser.parse_args()
source=args.source.read_bytes()
git=lambda b:hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
assert git(source)=="c6639b9e6a81ee73dcfa7a17f311d40455079351"
lean=str(args.lean.resolve());version=subprocess.check_output([lean,"--version"],text=True).strip()
assert subprocess.check_output([lean,"--githash"],text=True).strip()=="819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
cmd=[lean,"-DmaxHeartbeats=200000",str(args.source.resolve())];begin=time.monotonic()
r=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
out={"command":cmd,"lean":version,"source_git":git(source),"source_sha256":hashlib.sha256(source).hexdigest(),"exit":r.returncode,"seconds":time.monotonic()-begin,"stdout":r.stdout,"stderr":r.stderr}
args.receipt.write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps(out,ensure_ascii=False))
assert r.returncode==0 and not r.stderr and "SHIFTS_eq" in r.stdout
assert "sorryAx" not in r.stdout and not re.search(r":\d+:\d+: (?:warning|error):",r.stdout)
if "does not depend on any axioms" not in r.stdout:
    m=re.search(r"depends on axioms: \[([^\]]*)\]",r.stdout)
    assert m and all(x in {"propext","Classical.choice","Quot.sound"} for x in m[1].split(", "))
