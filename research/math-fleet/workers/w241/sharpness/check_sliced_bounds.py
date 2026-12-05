"""Recheck original certificate declarations in smaller modules, validating every source byte."""
import argparse,hashlib,json,os,re,runpy,shutil,subprocess,time
from pathlib import Path

ROOT=Path(os.environ["WORKER"])/"sharpness"
BUILD=Path("build").resolve()
OUT=Path("out").resolve();OUT.mkdir(exist_ok=True)
V=runpy.run_path(str(ROOT/"bounded/compile.py"))
LEAN=V["LEAN"];REV=V["REVISION"]
SPLITS={"PropagationBlock08":4,"PropagationBlock11":4,"GeometricBlock00":2,"GeometricBlock01":2,"GeometricBlock03":2}
TRUST={"propext","Quot.sound","Classical.choice"}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save(p,x):p.write_text(json.dumps(x,indent=2)+"\n")
def prepare():
    if (BUILD/"manifest.json").read_bytes()!=(ROOT/"bounded/modules.json").read_bytes():raise ValueError("original manifest differs")
    original=json.loads((BUILD/"manifest.json").read_bytes())["modules"]
    for r in original:
        if sha(BUILD/(r["name"]+".lean"))!=r["sha256"]:raise ValueError("original source differs: "+r["name"])
    rows={r["name"]:r for r in original}
    new={}
    for name,count in SPLITS.items():
        r=rows[name]
        text=(BUILD/(name+".lean")).read_text(encoding="utf-8")
        match=re.fullmatch(r"(import \w+\n\nnamespace ([\w.]+)\n\n)(.*?)(\n\nend \2\n)",text,flags=re.S)
        if not match:raise ValueError("unexpected original Lean module layout: "+name)
        head,namespace,body,tail=match.groups()
        defs=re.findall(r"set_option maxRecDepth [^\n]+\nset_option maxHeartbeats 0 in\ndef [^\n]+",body)
        if not defs or "\n".join(defs)!=body:raise ValueError("not every original declaration was preserved: "+name)
        names=[]
        for k in range(count):
            selected=defs[k*len(defs)//count:(k+1)*len(defs)//count]
            if not selected:raise ValueError("empty slice")
            part=name+"Part"+str(k)
            source=BUILD/(part+".lean");source.write_text(head+"\n".join(selected)+tail, encoding="utf-8", newline="\n")
            new[part]={"name":part,"original":name,"sha256":sha(source),"imports":r["imports"],"declarations":len(selected)}
            names.append(part)
        restored="\n".join((BUILD/(q+".lean")).read_text(encoding="utf-8")[len(head):-len(tail)] for q in names)
        if head+restored+tail!=text:raise ValueError("slices did not reconstruct the original source")
    replacement=[]
    orig_final=rows["Conclusion"]
    final=(BUILD/"Conclusion.lean").read_text(encoding="utf-8")
    for name in orig_final["imports"]:
        replacement.extend((q for q,v in new.items() if v["original"]==name) if name in SPLITS else [name])
    original_header="".join("import "+x+"\n" for x in orig_final["imports"])
    if not final.startswith(original_header+"\n"):raise ValueError("unexpected conclusion imports")
    proof=final[len(original_header):]
    final_path=BUILD/"SlicedConclusion.lean"
    final_path.write_text("".join("import "+x+"\n" for x in replacement)+proof, encoding="utf-8", newline="\n")
    if final_path.read_text(encoding="utf-8").split("\n\n",1)[1]!=final.split("\n\n",1)[1]:raise ValueError("numerical conclusion body changed")
    new["SlicedConclusion"]={"name":"SlicedConclusion","original":"Conclusion","sha256":sha(final_path),"imports":replacement,
         "original_checked_conclusion_sha256":orig_final["sha256"]}
    return rows,new

def check_derived(name,row):
    checked=json.loads((BUILD/"records"/(name+".json")).read_bytes())
    if checked["outer_provenance"]!=row:raise ValueError("wrong slice identity: "+name)
    V["check_record"](BUILD,row)
    if checked["stderr"] or checked["stdout"] or not checked["objects"]:raise ValueError("unexpected slice diagnostics")

def compile_one(name,rows,new):
    r=new[name]
    if name=="SlicedConclusion":
        for n,v in rows.items():
            if n not in SPLITS and n!="Conclusion":V["check_record"](BUILD,v)
        for n,v in new.items():
            if n!="SlicedConclusion":check_derived(n,v)
    else:
        for dep in r["imports"]:V["check_record"](BUILD,rows[dep])
    ver=subprocess.check_output([*LEAN,"--version"],text=True,encoding="utf-8").strip()
    if REV not in ver:raise ValueError("wrong Lean compiler")
    cmd=[*LEAN,"-o",name+".olean",name+".lean"]
    start=time.monotonic()
    proc=subprocess.run(cmd,cwd=BUILD,env={**os.environ,"LEAN_PATH":str(BUILD)},capture_output=True,text=True,encoding="utf-8")
    obj={p.name:sha(p) for p in BUILD.glob(name+".olean*")}
    rec={"name":name,"source_sha256":r["sha256"],"outer_provenance":r,"lean":ver,"command":cmd,"exit":proc.returncode,
         "seconds":round(time.monotonic()-start,3),"stdout":proc.stdout,"stderr":proc.stderr,"objects":obj}
    (OUT/"records").mkdir(exist_ok=True)
    save(OUT/"records"/(name+".json"),rec)
    print(name,"exit",proc.returncode,"seconds",rec["seconds"],flush=True)
    if proc.stdout:print(proc.stdout,flush=True)
    if proc.stderr:print(proc.stderr,flush=True)
    if proc.returncode or proc.stderr or name+".olean" not in obj:raise ValueError("unsuccessful Lean compilation")
    if name=="SlicedConclusion":
        expected="'W241Bounds.bounded_outcome_for_H2' depends on axioms: ["
        audited=[l for l in proc.stdout.splitlines() if l.startswith(expected) and l.endswith("]")]
        if len(audited)!=1 or not set(audited[0][len(expected):-1].split(", "))<=TRUST:raise ValueError("final axiom audit failed")
    elif proc.stdout:raise ValueError("unexpected slice output")
    for f in obj:shutil.copy2(BUILD/f,OUT/f)
    save(OUT/(name+"-sources.json"),{"worker":os.environ["GITHUB_SHA"],"original_commit":"b7dde29f7319a7658c94ff7d8fe452402436f169","derived":r})
    if name=="SlicedConclusion":
        save(OUT/"reconstructed-sources.json",new)

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("module");name=ap.parse_args().module
    rows,new=prepare()
    if name not in new:raise ValueError("invalid selected module")
    compile_one(name,rows,new)
