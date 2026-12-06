"""Compile each newly completed direct sparse-half proof under pinned Lean and audit fresh imports."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import traceback

ROOT = Path.cwd()
CONTROL = ROOT / "evidence"
FORMAL = ROOT / "formal"
OUT = ROOT / "result"
HERE = Path(__file__).resolve().parent
P = json.loads((HERE / "request.json").read_text())
assert P["roots"] and len(set(P["roots"])) == len(P["roots"])
assert set(P["roots"]) == {int(k) for k in P["prior_failures"]}
assert sorted(P["roots"]) == sorted(n for group in P["groups"] for n in group)
group_number = int(os.environ["W160_GROUP"])
assert 0 <= group_number < len(P["groups"])
P["roots"] = P["groups"][group_number]
print("RECOVERY GROUP", group_number, P["roots"], flush=True)
OUT.mkdir(exist_ok=True)
SOURCES = OUT / "sources"
OBJECTS = OUT / "objects"
SOURCES.mkdir()
OBJECTS.mkdir()
commands = []
statuses = {}
verdicts = {}
environment = {**os.environ, "LEAN_NUM_THREADS": "1"}
def dump(file, obj):
    (OUT / file).write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n")
def sha(raw):
    return hashlib.sha256(raw).hexdigest()
def blob(raw):
    return hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
def check_bytes(path, pin):
    raw = path.read_bytes()
    assert (len(raw), blob(raw), sha(raw)) == (pin["bytes"], pin["git_blob"], pin["sha256"]), path
    return raw
def command(label, args, cwd, env=environment, timeout=1800, echo=True):
    start = datetime.now(timezone.utc).isoformat()
    status = 124
    with (OUT/(label+".log")).open("wb") as log:
        try:
            child = subprocess.run(args, cwd=cwd, env=env, stdout=log, stderr=subprocess.STDOUT, timeout=timeout)
            status = child.returncode
        except subprocess.TimeoutExpired:
            log.write(b"\ncommand timeout\n")
    b=(OUT/(label+".log")).read_bytes()
    commands.append(dict(label=label,command=args,cwd=str(cwd),exit=status,started=start,stdout_sha256=sha(b)))
    dump("commands.json",commands)
    print("COMMAND", label, status, sha(b), args, flush=True)
    if echo or status:
        print("BEGIN RAW",label,len(b),sha(b),flush=True)
        print(b.decode(errors="replace"), end="", flush=True)
        print("\nEND RAW",label,flush=True)
    return status,b
def git(cwd,*args):
    return subprocess.check_output(["git","-C",str(cwd),*args],text=True).strip()
def perform():
    assert git(CONTROL,"rev-parse","HEAD")==os.environ["GITHUB_SHA"]
    assert git(FORMAL,"rev-parse","HEAD")==P["formal"]
    assert (FORMAL/"lean-toolchain").read_text().strip()==P["toolchain"]
    manifest=json.loads((FORMAL/"lake-manifest.json").read_bytes())
    packages={q["name"]:q["rev"] for q in manifest["packages"]}
    assert packages["mathlib"]==P["mathlib"]
    shutil.copyfile(FORMAL/"lake-manifest.json",OUT/"lake-manifest.json")
    shutil.copyfile(FORMAL/"lean-toolchain",OUT/"lean-toolchain")
    for name,pin in P["core"].items():
        (SOURCES/(name+".lean")).write_bytes(check_bytes(CONTROL/pin["path"],pin))
    for name,pin in P["inputs"].items(): check_bytes(CONTROL/name,pin)
    for name,pin in P["split_tools"].items(): check_bytes(HERE/name,pin)
    assert (HERE/"original-emitter.cjs").read_bytes() == (CONTROL/P["geometry"]/"lean/emit.cjs").read_bytes() + b"\nmodule.exports = { parsePacket, makeRoot };\n"
    orders = {}
    for n in P["roots"]:
        src=CONTROL/P["geometry"]
        packet = CONTROL / P["packet_paths"][str(n)]
        st,out=command("replay-"+str(n),["node",str(HERE/"replay-packet.cjs"),str(src),str(packet),str(n)],CONTROL,timeout=300)
        assert st==0 and json.loads(out)==P["policy_replays"][str(n)]
        st,out=command("emit-"+str(n),["node",str(src/"lean/emit.cjs"),str(packet),str(n),str(SOURCES/("Root"+str(n)+".lean"))],CONTROL,timeout=300)
        assert st==0 and json.loads(out)["simplex"]==n
        root_source = SOURCES/("Root"+str(n)+".lean")
        check_bytes(root_source, P["emitted"][str(n)])
        shutil.copyfile(root_source, OUT/("original-Root"+str(n)+".lean"))
        code,output=command("partition-"+str(n),["node",str(HERE/"split.cjs"),str(src),str(packet),str(n),str(SOURCES)],CONTROL,timeout=300)
        assert code==0
        generated=json.loads(output)
        assert generated["audit"]==P["split"][str(n)]["audit"]
        orders[n]=generated["order"]
        assert orders[n] == list(P["split"][str(n)]["modules"])
        for name in orders[n]: check_bytes(SOURCES/(name+".lean"),P["split"][str(n)]["modules"][name])
        dump("partition-"+str(n)+".json",generated)
    assert command("install-lean",["elan","toolchain","install",P["toolchain"]],FORMAL,timeout=900)[0]==0
    st,version=command("compiler",["lean","--version"],FORMAL,timeout=60)
    assert st==0 and P["lean_commit"] in version.decode()
    if command("mathlib-cache",["lake","exe","cache","get"],FORMAL,timeout=1800,echo=False)[0]:
        assert command("mathlib-cache-retry",["lake","exe","cache","get"],FORMAL,timeout=1800,echo=False)[0]==0
    assert all(git(FORMAL/".lake/packages"/name,"rev-parse","HEAD")==rev for name,rev in packages.items())
    st,paths=command("lean-path",["lake","env","printenv","LEAN_PATH"],FORMAL,timeout=180)
    assert st==0
    env={**environment, "LEAN_PATH":os.pathsep.join([str(OBJECTS),*[str((FORMAL/p).resolve()) for p in paths.decode().strip().split(os.pathsep) if p]])}
    def build(name):
        source=SOURCES/(name+".lean")
        obj=OBJECTS/(name+".olean")
        st,raw=command("module-"+name,["lean","-j1","--root="+str(SOURCES),"--json","-o",str(obj),str(source)],FORMAL,env)
        msgs=[json.loads(s) for s in raw.splitlines() if s] if st==0 else []
        good=st==0 and obj.is_file() and obj.stat().st_size>0 and all(x["severity"]!="error" and "declaration uses 'sorry'" not in x.get("data","") for x in msgs)
        statuses[name]=dict(ok=good,exit=st,source_sha256=sha(source.read_bytes()),log_sha256=sha(raw))
        if good: statuses[name]["object_sha256"]=sha(obj.read_bytes())
        dump("modules.json",statuses)
        return good
    for name in P["core_order"]:
        if not build(name): raise RuntimeError("common module rejected: "+name)
    if group_number==0 and "auxiliary" in P:
        auxiliary_ok = True
        for name,pin in P["auxiliary"]["sources"].items():
            (SOURCES/(name+".lean")).write_bytes(check_bytes(CONTROL/pin["path"],pin))
            if not build(name):
                auxiliary_ok = False
                break
        if auxiliary_ok:
            targets=P["auxiliary"]["targets"]
            aux=SOURCES/"FreshSupportAdapter.lean"
            aux.write_text("import TenSupportTable\n"+"".join("#check "+t+"\n#print axioms "+t+"\n" for t in targets))
            code,body=command("fresh-SupportAdapter",["lean","-j1","--root="+str(SOURCES),str(aux)],FORMAL,env,timeout=300)
            output=body.decode()
            reports={}
            for t in targets:
                match=re.search(re.escape("'"+t+"'")+r" depends on axioms:\s*\[([^\]]*)\]",output)
                axioms=[] if match is None else [a.strip() for a in match[1].split(",") if a.strip()]
                no_axioms="'"+t+"' does not depend on any axioms" in output
                allowed=(match is not None or no_axioms) and set(axioms)<={"propext","Classical.choice","Quot.sound"}
                reports[t]={"ok":code==0 and t+" " in output and allowed,"axioms":axioms}
            auxiliary_ok=all(r["ok"] for r in reports.values())
            dump("support-axioms.json",reports)
        dump("support-verdict.json",{"ok":auxiliary_ok,"targets":P["auxiliary"]["targets"]})
        print("CONDITIONAL SUPPORT ADAPTER",auxiliary_ok,flush=True)
    for n in P["roots"]:
        name="Root"+str(n)
        target="W160Ten"+name+".sparse_root"
        try:
            for part in orders[n]:
                if not build(part): raise RuntimeError('rejected submodule: '+part)
            audit=SOURCES/("Fresh"+name+".lean")
            audit.write_text("import "+name+"\n#check "+target+"\n#print axioms "+target+"\n")
            st,raw=command("fresh-"+name,["lean","-j1","--root="+str(SOURCES),str(audit)],FORMAL,env,timeout=300)
            txt=raw.decode()
            assert st==0 and target+" : W160TenCover.Good " in txt and "sorryAx" not in txt
            m=re.search(re.escape("'"+target+"'")+r" depends on axioms:\s*\[([^\]]*)\]",txt)
            assert m
            axioms=sorted(a.strip() for a in m[1].split(",") if a.strip())
            assert set(axioms)<={"propext","Classical.choice","Quot.sound"}
            verdicts[str(n)]=dict(ok=True,declaration=target,axioms=axioms,fresh_stdout_sha256=sha(raw))
        except Exception:
            verdicts[str(n)]=dict(ok=False,error=traceback.format_exc())
        print("PER-ROOT", n, json.dumps(verdicts[str(n)]),flush=True)
        dump("roots.json",verdicts)
    assert len(verdicts)==len(P["roots"]) and all(v["ok"] for v in verdicts.values())
    if group_number==0 and "auxiliary" in P: assert auxiliary_ok, "independent support adapter did not pass"
try:
    perform()
    final=dict(ok=True,verdict="accepted")
except Exception:
    final=dict(ok=False,verdict="failed",error=traceback.format_exc())
final.update(event=os.environ["GITHUB_SHA"],run=os.environ["GITHUB_RUN_ID"],roots=verdicts)
dump("verdict.json",final)
print("FINAL NATIVE VERDICT",json.dumps(final),flush=True)
raise SystemExit(0 if final["ok"] else 1)
