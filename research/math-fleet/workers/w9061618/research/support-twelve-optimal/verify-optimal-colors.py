"""Independently verify every physical line and compile the full palette-12 bank."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import zipfile

p=argparse.ArgumentParser()
p.add_argument("pack",type=Path)
p.add_argument("original",type=Path)
p.add_argument("dest",type=Path)
p.add_argument("rank",choices=["ten","eleven"])
p.add_argument("--lean",type=Path)
p.add_argument("--commit",required=True)
args=p.parse_args()
pack=args.pack.resolve()
dest=args.dest.resolve()
dest.mkdir(parents=True,exist_ok=True)
receipts=dest/"receipts"
receipts.mkdir(exist_ok=True)
bank="rank-"+args.rank
blob,count,line_count,changes={
    "ten":("8c6c32d5125d2b6b897d5d35c0daf163a2559c6f",5401,298222,213),
    "eleven":("0ee402402929719ea8a35e89184e3157912fcc06",2494,139664,157)
}[args.rank]
archive=args.original/bank/"sources-and-complete-checker-receipts.zip"
data=archive.read_bytes()
assert hashlib.sha1(f"blob {len(data)}\0".encode()+data).hexdigest()==blob
with zipfile.ZipFile(archive) as z:
    for n in ("codes.txt","models.txt","E19Packed.lean","E19FastPacked.lean"):
        (dest/n).write_bytes(z.read(n))
generated=dest/"independent-replay"
subprocess.run(["node",str(pack/"tighten-hard-palettes.mjs"),str(dest/"models.txt"),
                str(dest/"codes.txt"),str(generated)],check=True)
for n in ("codes-12.txt","changed-codes.txt","summary.json"):
    assert (generated/n).read_bytes()==(pack/bank/n).read_bytes(), n

def codes(path):
    out=[]
    for i,line in enumerate(path.read_text().splitlines()):
        idx,code=map(int,line.split())
        assert idx==i
        out.append(code)
    assert len(out)==count
    return out

def digits(value,n):
    out=[]
    for _ in range(n):
        value,k=divmod(value,16)
        out.append(k)
    assert value==0
    return out

models=[list(map(int,s.split())) for s in (dest/"models.txt").read_text().splitlines()]
assert len(models)==count==len(set(map(tuple,models)))
old=codes(dest/"codes.txt")
new=codes(pack/bank/"codes-12.txt")
lines_total=edited=0
for large,prev,next_code in zip(models,old,new,strict=True):
    assert len(large)==(10 if args.rank=="ten" else 11)
    assert all(0<m<4096 and m.bit_count()>=3 for m in large)
    assert all((x&y).bit_count()<=1 for i,x in enumerate(large) for y in large[:i])
    lines=list(large)
    for i in range(13):
        for j in range(i):
            if not any(m&(1<<i) and m&(1<<j) for m in large):
                lines.append(1<<i|1<<j)
    assert len(set(lines))==len(lines)
    spoke=[i for i,x in enumerate(lines) if x&4096]
    assert [lines[i] for i in spoke]==[4096|(1<<i) for i in range(12)]
    before=digits(prev,len(lines))
    after=digits(next_code,len(lines))
    assert max(before)<13 and max(after)<12
    assert len({after[i] for i in spoke})==12
    for i,x in enumerate(lines):
        for j,y in enumerate(lines[:i]):
            if x&y:
                assert before[i]!=before[j] and after[i]!=after[j]
    assert (prev!=next_code)==(len(set(before))==13)
    edited+=prev!=next_code
    lines_total+=len(lines)
assert edited==changes and lines_total==line_count
summary={"source_commit":args.commit,"original_git_blob":blob,"models":count,
         "physical_assignments":line_count,"new_colorings":edited,"palette":12,
         "distinct_required_spokes":12,"models_sha256":hashlib.sha256((dest/"models.txt").read_bytes()).hexdigest(),
         "new_codes_sha256":hashlib.sha256((pack/bank/"codes-12.txt").read_bytes()).hexdigest()}
(receipts/"independent.json").write_text(json.dumps(summary,indent=2)+"\n")
print(json.dumps(summary),flush=True)
if args.lean is None:
    raise SystemExit(0)
lean=str(args.lean.resolve())
version=subprocess.check_output([lean,"--version"],text=True)
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
(receipts/"version.txt").write_text(version)
(receipts/"commit.txt").write_text(args.commit+"\n")
audit={}
def build(name,expected=None):
    cmd=[lean,"-j1","-DElab.async=false","-DwarningAsError=true","--json","-o",name+".olean",name+".lean"]
    child=subprocess.run(cmd,cwd=dest,env=dict(os.environ,LEAN_PATH=str(dest)),capture_output=True)
    for ext,raw in (("command",(shlex.join(cmd)+"\n").encode()),("stdout",child.stdout),("stderr",child.stderr),
                    ("exit",(str(child.returncode)+"\n").encode())):
        (receipts/(name+"."+ext)).write_bytes(raw)
    if child.returncode:
        print((child.stdout+child.stderr).decode(errors="replace"),flush=True)
    child.check_returncode()
    assert b"sorryAx" not in child.stdout+child.stderr
    logs=[json.loads(s).get("data","") for s in child.stdout.splitlines() if s.strip()]
    if expected:
        matches=[s for s in logs if "'"+expected+"'" in s]
        assert len(matches)==1,(expected,logs)
        msg=matches[0]
        m=re.search(r"depends on axioms: \[(.*?)\]",msg)
        assert "does not depend on any axioms" in msg or (m and set(m[1].split(", "))<={"propext","Quot.sound","Classical.choice"}),msg
    audit[name]={"lean_sha256":hashlib.sha256((dest/(name+".lean")).read_bytes()).hexdigest(),
                 "olean_sha256":hashlib.sha256((dest/(name+".olean")).read_bytes()).hexdigest(),"exit":0,"audits":logs}
    print(name,"accepted",flush=True)
def write(name,lines):
    (dest/(name+".lean")).write_text("\n".join(lines)+"\n")
build("E19Packed")
build("E19FastPacked","E19Packed.Fast.quick_sound")
shutil.copyfile(pack/"E19TwelveBank.lean",dest/"E19TwelveBank.lean")
build("E19TwelveBank","E19TwelveBank.append")
prefix="E19Twelve"+args.rank.title()
nodes=[]
for start in range(0,count,32):
    name=prefix+"Page"+str(start//32)
    entries=[f"  ([{','.join(map(str,models[i]))}],0x{new[i]:x})" for i in range(start,min(start+32,count))]
    write(name,["import E19TwelveBank","namespace "+name,"set_option maxRecDepth 100000","set_option maxHeartbeats 0",
                "def rows : List (List Nat × Nat) := [",",\n".join(entries),"]",
                "theorem checked : E19TwelveBank.Sound rows :=",
                "  List.all_eq_true.mp (E19Packed.Fast.all_good 12 rows (by decide +kernel))",
                "end "+name,"#print axioms "+name+".checked"])
    build(name,name+".checked")
    nodes.append(name)
lev=0
while len(nodes)>1:
    parents=[]
    for start in range(0,len(nodes),8):
        group=nodes[start:start+8]
        name=prefix+("Bank" if len(nodes)<=8 else "L"+str(lev)+"G"+str(start//8))
        term=group[-1]+".checked"
        for child in reversed(group[:-1]):
            term="E19TwelveBank.append "+child+".checked ("+term+")"
        write(name,["import "+c for c in group]+["namespace "+name,
              "def rows := "+" ++ ".join(c+".rows" for c in group),
              "theorem checked : E19TwelveBank.Sound rows := "+term,
              "end "+name,"#print axioms "+name+".checked"])
        build(name,name+".checked")
        parents.append(name)
    nodes=parents
    lev+=1
assert nodes==[prefix+"Bank"]
(receipts/"complete.json").write_text(json.dumps({**summary,"final":nodes[0]+".checked","module_count":len(audit),"modules":audit},indent=2)+"\n")
