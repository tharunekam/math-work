"""Build the submitted theorem and its symmetry consequences from pinned sources."""
from datetime import datetime, timezone
from hashlib import sha1, sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import time

TARGET = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R1.H4"
FILES = {"reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R1.H4.R1.lean":{"sha256":"538669a00766e638083f5f3b87d06ac8cbe5342d61741ab28ba4567218111a88","bytes":3001,"git_blob":"357e323b1e96ed5d072bf95aa7b3e13c22a66874"},"proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R1.H4.R1.H1.lean":{"sha256":"13b508a5a50f133f191f38787e4f4f4efbbe9dd9329717f6a1c097165e3b30f9","bytes":474115,"git_blob":"27af5b6b0c6e46c3943a009b8cc0aa1c138d074f"},"proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R1.H4.R1.H2.lean":{"sha256":"d08129ae6b4c7c0f5d8f7a7c33ad7457a784a166f50f1dcd3ac12a1f7bfb7cdf","bytes":508211,"git_blob":"a0a29a678664f85a5d60d8e728e3723eeeb2547e"}}
def digest(data):
    return sha256(data).hexdigest()

def git_blob(data):
    return sha1(f"blob {len(data)}\0".encode() + data).hexdigest()

def module_name(stem):
    return "OMAReductions.R_" + stem.replace(".", "_")

def stage(canonical, worker, staged, result):
    tree = staged / "OMAReductions"
    tree.mkdir(parents=True, exist_ok=True)
    result.mkdir(exist_ok=True)
    order = []
    evidence = {}
    parts = TARGET.split(".")
    prerequisites = [".".join(parts[:i+1]) for i,part in enumerate(parts) if re.fullmatch(r"R[1-9]\d*",part)]
    for stem in prerequisites + [TARGET+".R1"]:
        path = "reductions/"+stem+".lean"
        if stem == TARGET+".R1":
            assert path in FILES
            data = (worker/"packet"/path).read_bytes()
            assert digest(data)==FILES[path]["sha256"] and git_blob(data)==FILES[path]["git_blob"]
        else:
            data = (canonical/path).read_bytes()
            expected = subprocess.check_output(["git","-C",str(canonical),"rev-parse","HEAD:"+path]).decode().strip()
            assert git_blob(data)==expected
            if stem == prerequisites[-1]:
                assert expected=="3f78bd593c6c09d647389cceb73e9a40afe769ab"
        mod = module_name(stem)
        (tree/(mod.split(".",1)[1]+".lean")).write_bytes(data)
        order.append(mod)
        evidence[path]={"sha256":digest(data),"blob":git_blob(data)}
    for name,hyp in (("CaseFalse","H1"),("CaseTrue","H2")):
        path="proofs/"+TARGET+".R1."+hyp+".lean"
        data=(worker/"packet"/path).read_bytes()
        assert digest(data)==FILES[path]["sha256"] and git_blob(data)==FILES[path]["git_blob"]
        lines=data.decode().splitlines(keepends=True)
        start=next(i for i,line in enumerate(lines) if line.startswith("namespace "))
        before="".join(lines[:start])
        rest="".join(lines[start:])
        binding="theorem OMA.solution : OMA.R_"+(TARGET+".R1").replace(".","_")+"."+hyp+" := by"
        assert rest.count(binding)==1 and "_root_.W" not in rest and "namespace _root_" not in rest
        wrapped=before+"namespace W840"+name+"\n\n"+rest.replace("theorem OMA.solution :","theorem closed :",1)+"\nend W840"+name+"\n\n#print axioms W840"+name+".closed\n"
        (staged/(name+".lean")).write_text(wrapped)
        evidence[path]={"sha256":digest(data),"blob":git_blob(data)}
        order.append(name)
    for name in ("OrderedTripleSymmetry","Complete"):
        data=(worker/"corollaries"/(name+".lean")).read_bytes()
        assert not re.search(rb"(?m)^\s*(?:axiom|sorry|admit)\b", data)
        (staged/(name+".lean")).write_bytes(data)
        order.append(name)
    order.remove("OrderedTripleSymmetry")
    order.insert(0,"OrderedTripleSymmetry")
    assert len(order)==12 and len(evidence)==10
    manifest={"modules":order,"source_files":evidence,"new_reducer":module_name(TARGET+".R1"),
              "generated":{m:digest((staged/(m.replace(".","/")+".lean")).read_bytes()) for m in order}}
    (staged/"manifest.json").write_text(json.dumps(manifest,indent=2)+"\n")
    (result/"staging.json").write_bytes((staged/"manifest.json").read_bytes())

def check(staged, out, compiler):
    manifest=json.loads((staged/"manifest.json").read_bytes())
    (out/"OMAReductions").mkdir(exist_ok=True)
    results={}
    allowed={"propext","Classical.choice","Quot.sound"}
    for mod in manifest["modules"]:
        relative=mod.replace(".","/")
        source=staged/(relative+".lean")
        obj=out/(relative+".olean")
        orig=mod.startswith("OMAReductions.") and mod!=manifest["new_reducer"]
        cmd=[compiler,"-j1","-DautoImplicit=false"]+([] if orig else ["-DwarningAsError=true"])+["--json","--root="+str(staged),"-o",str(obj),str(source)]
        expected=re.findall(r"(?m)^#print axioms ([\w.]+)\s*$",source.read_text())
        if mod in ("OrderedTripleSymmetry","Complete"):
            assert len(expected)==(16 if mod=="OrderedTripleSymmetry" else 7)
        log=out/(mod+".log")
        start=time.monotonic()
        with log.open("wb") as f:
            try:rc=subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT,timeout=2400).returncode
            except subprocess.TimeoutExpired:rc=124
        warnings=[]
        errors=[]
        audits={}
        for line in log.read_bytes().splitlines():
            try:row=json.loads(line)
            except ValueError:continue
            message=row.get("data","")
            if row.get("severity")=="warning":warnings.append(message)
            if row.get("severity")=="error":errors.append(message)
            m=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",message.strip())
            if m:audits[m[1]]=[x.strip() for x in m[2].split(",") if x.strip()]
            m=re.fullmatch(r"'([^']+)' does not depend on any axioms",message.strip())
            if m:audits[m[1]]=[]
        ok=rc==0 and obj.is_file() and not errors and (orig or not warnings) and set(expected).issubset(audits) and all(not (set(ax)-allowed) for ax in audits.values())
        results[mod]={"accepted":ok,"command":cmd,"exit":rc,"seconds":round(time.monotonic()-start,3),"source_sha256":digest(source.read_bytes()),"stdout_sha256":digest(log.read_bytes()),"warnings":warnings,"errors":errors,"axioms":audits}
        record={"registered":TARGET,"all_accepted":len(results)==len(manifest["modules"]) and all(v["accepted"] for v in results.values()),"modules":results}
        (out/"integrated-receipt.json").write_text(json.dumps(record,indent=2)+"\n")
        print(mod,rc,ok,audits,flush=True)
        if not ok:
            print(log.read_text(errors="replace")[-5000:],flush=True)
            return 1
    return 0

if __name__=="__main__":
    if sys.argv[1]=="stage":
        stage(*[Path(s) for s in sys.argv[2:]])
    elif sys.argv[1]=="check":
        raise SystemExit(check(Path(sys.argv[2]),Path(sys.argv[3]),sys.argv[4]))
    else:
        raise ValueError(sys.argv[1])
