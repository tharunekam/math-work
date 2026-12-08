"""Check one stage of the complete 40-digit-root Lean proof and archive its actual compiler inputs."""
from hashlib import sha256
from pathlib import Path
import json
import os
import shutil
import subprocess
import sys

mode,number=sys.argv[1],int(sys.argv[2])
assert mode in {"pilot","prime","row","final"}
here=Path(__file__).resolve().parent
formal=Path("formal").resolve()
obj=formal/".lake/build/lib/lean"
obj.mkdir(parents=True,exist_ok=True)
incoming=Path("incoming/objects")
if incoming.is_dir():
    for f in incoming.iterdir():
        if f.is_file():shutil.copy2(f,obj/f.name)
bundle=Path("bundle")
sources=bundle/"sources";objects=bundle/"objects";logs=bundle/"commands"
for p in (sources,objects,logs):p.mkdir(parents=True,exist_ok=True)
generated=Path("generated")
subprocess.run(["node",str(here/"generate-whole-H2-shell-lean.js"),mode,str(number),str(generated)],check=True)
info=json.loads((generated/"stage.json").read_text())
assert info["pairs"]==16478 and info["offsets"]==16349 and info["primes"]==650
assert info["indices"]==[195,98] and info["fibonacci_values"]==375
for p in generated.glob("*.lean"):shutil.copyfile(p,formal/p.name)
if mode=="pilot":
    affine=here.parents[2]/"six-spoke-shearer/reconstructed-inputs/affine-primality"
    for p in (here/"FiniteShell.lean",here/"CertifiedProthRoots.lean",affine/"ElementaryEC.lean",affine/"ElementaryECReplay.lean"):
        shutil.copyfile(p,formal/p.name)
    names=["FiniteShell","Shell16Numbers","Shell16Row000","Shell16Row002","Shell16Row080","Shell16Row194",
           "CertifiedProthRoots","ElementaryEC","ElementaryECReplay","Shell16Prime000Checked"]
elif mode=="row":names=[f"Shell16Row{i:03}" for i in range(number*20,min(195,(number+1)*20)) if i not in {0,2,80,194}]
elif mode=="prime":names=[f"Shell16Prime{i:03}Checked" for i in range(25*number,min(650,25*(number+1))) if i!=0]
else:
    for n in [f"Shell16Row{i:03}" for i in range(195)]+[f"Shell16Prime{i:03}Checked" for i in range(650)]:
        if not (obj/(n+".olean")).is_file():raise RuntimeError("Missing certified module "+n)
    names=["Shell16Arithmetic","Shell16Verified"]
lake=os.environ["FIBONACCI_NATIVE_LAKE"]
pin=os.environ["SHELL_CHECK_SOURCE"]
assert subprocess.check_output(["git","-C","proofs","rev-parse","HEAD"],text=True).strip()==pin
records={}
def check(label,source,build):
    cmd=[lake,"env","lean","-DwarningAsError=true"]
    if build:cmd+=["-o",str(Path(".lake/build/lib/lean")/(label+".olean"))]
    cmd+=[source.name]
    proc=subprocess.run(cmd,cwd=formal,capture_output=True,timeout=4500)
    record={"cwd":str(formal),"argv":cmd,"source_sha256":sha256(source.read_bytes()).hexdigest(),
            "exit":proc.returncode,"stdout":proc.stdout.decode(errors="replace"),"stderr":proc.stderr.decode(errors="replace")}
    (logs/(label+".json")).write_text(json.dumps(record,indent=2)+"\n")
    shutil.copyfile(source,sources/source.name)
    print(label,"exit",proc.returncode,record["stdout"],record["stderr"],flush=True)
    if proc.returncode:raise RuntimeError(label)
    if build:
        assert (obj/(label+".olean")).is_file()
        for f in obj.glob(label+".olean*"):
            if f.is_file():shutil.copyfile(f,objects/f.name)
        records[label]=sha256((obj/(label+".olean")).read_bytes()).hexdigest()
    return record["stdout"]

failed=[]
for name in names:
    try:check(name,formal/(name+".lean"),True)
    except (RuntimeError,subprocess.TimeoutExpired) as err:
        failed.append(str(err))
        if mode!="pilot":break
if failed:raise RuntimeError("Failed modules: "+", ".join(failed))
if mode=="final":
    aid="FullShellFinalAudit";af=formal/(aid+".lean")
    exports=["A154258.Shell16Table.entire_prime_square_shell","A154258.Shell16Table.palette_is_prime",
             "A154258.Shell16Table.all_inputs_of_primes","A154258.Shell16Table.cover",
             "A154258.FiniteShell.complete_shell","A154258.FiniteShell.witness_sound"]
    af.write_text("import Shell16Verified\n"+"".join("#print axioms "+n+"\n" for n in exports))
    text=check(aid,af,False)
    for n in exports:
        lines=[line for line in text.splitlines() if line.startswith("'"+n+"' ")]
        assert len(lines)==1
        msg=lines[0].split("' ",1)[1]
        if msg=="does not depend on any axioms":continue
        assert msg.startswith("depends on axioms: [") and msg.endswith("]")
        assert set(msg.split("[",1)[1][:-1].split(", "))<={"propext","Classical.choice","Quot.sound"}
receipt={"source":pin,"mode":mode,"shard":number,"input":info,"lean":Path("result/lean-version.txt").read_text().strip(),
         "modules":records,"github_run":os.environ["GITHUB_RUN_ID"],"exit":0}
(logs/("receipt-"+mode+"-"+str(number)+".json")).write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps(receipt),flush=True)
