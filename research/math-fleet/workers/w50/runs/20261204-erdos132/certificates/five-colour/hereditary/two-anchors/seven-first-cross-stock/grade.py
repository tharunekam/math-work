"""Stock kernel, source binding and same-run exact-object restore for each stage."""
import hashlib,json,os,re,shutil,subprocess,sys
from pathlib import Path

here=Path(__file__).resolve().parent
out=Path(sys.argv[1]).resolve()
mode=sys.argv[2]
limits={"a":[0,1,2],"b":[3,4,5],"c":[6,7],"d":[8,9]}
env=dict(os.environ)
env["LEAN_PATH"]=str(out)+os.pathsep+env.get("LEAN_PATH","")
gh=os.environ["GITHUB_SHA"]
man=json.loads((here/"manifest.json").read_text(encoding="utf8"))
expected={d["module"]:d["sha256"] for d in man["source"]+man["generated"]}
ver=subprocess.check_output(["lean","--version"],text=True,env=env).strip()
if "4.33.1" not in ver or "819816b2e0a3" not in ver:raise RuntimeError(ver)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
if mode in limits:names=["FourSpokeCertificateCore"]+["SevenSpokePage"+str(j) for j in limits[mode]]
elif mode=="geometry":names=["FourSpokeCertificateCore","FourSpokeChart","IntegerPolynomialTape","FourSpokeTapeChart","FourSpokeTerminal"]
elif mode=="final":
    path=Path(sys.argv[3]).resolve()
    ready=set()
    for producer in ["a","b","c","d","geometry"]:
        root=path/("w50-seven-first-cross-"+producer)
        log=json.loads((root/"receipt.json").read_text(encoding="utf8"))
        if not log["passed"] or log["commit"]!=gh or log["version"]!=ver or log["stage"]!=producer:raise RuntimeError("wrong provider receipt for "+producer)
        for item in log["modules"]:
            n=item["module"]
            if sha(out/(n+".lean"))!=item["source"] or expected[n]!=item["source"]:raise RuntimeError("provider source mismatch: "+n)
            for filename,digest in item["objects"].items():
                if sha(root/filename)!=digest:raise RuntimeError("provider object mismatch: "+filename)
                target=out/filename
                if not target.exists():shutil.copyfile(root/filename,target)
                elif sha(target)!=digest:raise RuntimeError("inconsistent duplicate: "+filename)
            ready.add(n)
    if set(expected)-{"SevenFourSpoke","SevenUnmarked"}!=ready:raise RuntimeError("incomplete imported object bank")
    names=["SevenFourSpoke","SevenUnmarked"]
else:raise RuntimeError("unknown stage")
receipt={"commit":gh,"version":ver,"stage":mode,"passed":False,"modules":[]}
allow={"propext","Classical.choice","Quot.sound"}
def save():(out/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf8")
save()
for n in names:
    f=out/(n+".lean")
    text=f.read_text(encoding="utf8")
    if sha(f)!=expected[n]:raise RuntimeError("input hash differs: "+n)
    if re.search(r"\b(sorry|admit|native_decide)\b|^\s*(axiom|unsafe)\s",text,re.M):raise RuntimeError("unaccepted token: "+n)
    command=["lean","-j1","-M5000","-o",n+".olean",n+".lean"]
    print("CHECK "+n,flush=True)
    r=subprocess.run(command,env=env,cwd=out,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log=r.stdout.decode("utf8",errors="replace")
    print(log,flush=True)
    reports=dict(re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log))
    wanted=set(re.findall(r"^#print axioms ([\w.]+)",text,re.M))
    ok=r.returncode==0 and wanted<=set(reports) and "uses 'sorry'" not in log and all(set(filter(None,map(str.strip,a.split(","))))<=allow for a in reports.values())
    objects={p.name:sha(p) for p in out.glob(n+".olean*")}
    receipt["modules"].append(dict(module=n,source=sha(f),objects=objects,command=command,exit=r.returncode,stdout=log,approved=ok))
    save()
    if not ok or n+".olean" not in objects:raise SystemExit(1)
receipt["passed"]=True
save()
