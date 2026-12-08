"""Rebuild every certificate and check the original finite H2 statement in the pinned Lean kernel."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha1,sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

pin="e5af526f65a0bd8d4158c4f8ef7da9ae265457a2"
files={
  "research/math-fleet/workers/w47/runs/a154258/six-spoke-shearer/reconstructed-inputs/affine-primality/ElementaryEC.lean": "76ce429d3392a1a6273c09572b691d9331aeef66",
  "research/math-fleet/workers/w47/runs/a154258/six-spoke-shearer/reconstructed-inputs/affine-primality/ElementaryECReplay.lean": "747c43d8de2d2050524666e533a890d8379ab92b",
  "research/math-fleet/workers/w47/runs/a154258/six-spoke-shearer/reconstructed-inputs/affine-primality/generate-lean-links.js": "634589b3a2f1600a6c6b0761102dd994ece3574e",
  "research/math-fleet/workers/w47/runs/a154258/analysis/prime-square-sieve/sparse-displacement-20261208/CertifiedProthRoots.lean": "09db9e441eb56388f3bc30759a8ddab9979a798c",
  "research/math-fleet/workers/w47/runs/a154258/analysis/prime-square-sieve/sparse-displacement-20261208/generate-obstruction-shell-lean.js": "e8484bf86dfc679946273068b53d7f5ea621961b",
  "research/math-fleet/workers/w47/runs/a154258/analysis/prime-square-sieve/sparse-displacement-20261208/proth-simultaneous.json": "9f7705dffbd05cd132ad2474c33f0ca0d9bef961",
  "research/math-fleet/workers/w47/runs/a154258/analysis/prime-square-sieve/sparse-displacement-20261208/strong-elliptic-competitors-B16.json": "9bb963ee87455092fc2cccce8cb9c1b22bc17d2c"
}
proofs=Path("proofs").resolve()
formal=Path("formal").resolve()
out=Path("result/obstruction16").resolve()
out.mkdir(parents=True,exist_ok=True)
assert subprocess.check_output(["git","-C",str(proofs),"rev-parse","HEAD"],text=True).strip()==pin
for name,blob in files.items():
    buf=(proofs/name).read_bytes()
    assert sha1(b"blob "+str(len(buf)).encode()+b"\0"+buf).hexdigest()==blob
generated=out/"generated"
subprocess.run(["node",str(proofs/"research/math-fleet/workers/w47/runs/a154258/analysis/prime-square-sieve/sparse-displacement-20261208/generate-obstruction-shell-lean.js"),str(generated)],check=True)
info=json.loads((generated/"manifest.json").read_text())
assert info["actual_inputs"]==11 and len(info["roots"])==5 and len(list(generated.glob("*.lean")))==58
for name in ["ElementaryEC.lean","ElementaryECReplay.lean","CertifiedProthRoots.lean"]:
    orig=next(proofs/f for f in files if f.endswith("/"+name))
    shutil.copyfile(orig,formal/name)
for item in generated.glob("*.lean"):shutil.copyfile(item,formal/item.name)
obj=Path(".lake/build/lib/lean")
(formal/obj).mkdir(parents=True,exist_ok=True)
lake=os.environ["FIBONACCI_NATIVE_LAKE"]
def check(name):
    cmd=[lake,"env","lean","-DwarningAsError=true","-o",str(obj/(name+".olean")),name+".lean"]
    sub=out/name;sub.mkdir(exist_ok=True)
    (sub/"command.json").write_text(json.dumps({"cwd":str(formal),"argv":cmd})+"\n")
    with (sub/"stdout").open("wb") as stdout,(sub/"stderr").open("wb") as stderr:
        proc=subprocess.run(cmd,cwd=formal,stdout=stdout,stderr=stderr,timeout=2800)
    (sub/"exit").write_text(str(proc.returncode)+"\n")
    if proc.returncode:
        print(name,(sub/"stdout").read_text()[-18000:],(sub/"stderr").read_text()[-18000:],flush=True)
        return False
    assert (formal/obj/(name+".olean")).is_file()
    print("checked",name,flush=True)
    return True

def chain(i):
    prefix="Escape16Prime"+str(i)
    mods=sorted(x.stem for x in generated.glob(prefix+"*.lean"))
    assert mods and mods[0]==prefix+"Base" and mods[-1]==info["roots"][i]["finalModule"]
    return all(check(name) for name in mods)

with ThreadPoolExecutor(max_workers=2) as pool:
    ec=pool.submit(check,"ElementaryEC")
    rt=pool.submit(check,"CertifiedProthRoots")
    base_ok=ec.result()
    replay_ok=check("ElementaryECReplay") if base_ok else False
    root_ok=rt.result()
if not replay_ok:raise SystemExit("Elementary elliptic reduction did not compile")
with ThreadPoolExecutor(max_workers=2) as pool:results=list(pool.map(chain,range(5)))
if not root_ok or not all(results):raise SystemExit("One or more prime proofs failed; inspect module receipts")
assert check(info["final"])
names=info["exports"]+[r["finalTheorem"] for r in info["roots"]]+["A154258.CertifiedProth.obstruction_root_16_prime"]
audit=formal/"FullShellAudit.lean"
audit.write_text("import "+info["final"]+"\n"+"".join("#print axioms "+x+"\n" for x in names))
command=[lake,"env","lean","-DwarningAsError=true",audit.name]
res=subprocess.run(command,cwd=formal,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,timeout=900)
(out/"axioms.stdout").write_text(res.stdout);(out/"axioms.stderr").write_text(res.stderr);(out/"axioms.exit").write_text(str(res.returncode)+"\n")
assert res.returncode==0
allowed={"propext","Classical.choice","Quot.sound"};audit_table={}
for name in names:
    rows=[s for s in res.stdout.splitlines() if s.startswith("'"+name+"' ")]
    assert len(rows)==1
    m=re.search(r"depends on axioms: \[([^\]]*)\]",rows[0])
    assert m or "does not depend on any axioms" in rows[0]
    axioms=[] if not m else [x.strip() for x in m.group(1).split(",") if x.strip()]
    assert set(axioms)<=allowed
    audit_table[name]=axioms
source_manifest={f.name:sha256(f.read_bytes()).hexdigest() for f in generated.glob("*.lean")}
record={"source":pin,"source_blobs":files,"generated_sources_sha256":source_manifest,"compiled_modules":61,"root_prime_digits":40,
        "competing_prime_count":5,"registered_H2_inputs":11,"axioms":audit_table,"axiom_command":command,"lean":Path("result/lean-version.txt").read_text().strip(),"result":"accepted","exit":0}
(out/"receipt.json").write_text(json.dumps(record,indent=2)+"\n")
print(json.dumps(record),flush=True)
