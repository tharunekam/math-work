"""Compile the four sibling cases against the canonical parent reduction."""
from hashlib import sha1, sha256
from pathlib import Path
import json
import re
import subprocess
import sys
import time

def digest(data):
    return sha256(data).hexdigest()

def git_blob(data):
    return sha1(f"blob {len(data)}\0".encode()+data).hexdigest()

def module_name(path):
    return "OMAReductions.R_"+Path(path).stem.replace(".","_")

def stage(canonical, inputs, evidence, staged, result):
    packet=json.loads((evidence/"sources.json").read_bytes())
    assert len(packet["sources"])==13 and len(packet["canonical_reductions"])==7
    assert subprocess.check_output(["git","-C",str(canonical),"rev-parse","HEAD"]).decode().strip()==packet["canonical"]
    (staged/"OMAReductions").mkdir(parents=True,exist_ok=True)
    result.mkdir(exist_ok=True)
    order=[]; sources={}; originals=[]
    def write(mod,data):
        assert mod not in order
        (staged/(mod.replace(".","/")+".lean")).write_bytes(data)
        order.append(mod)
    write("E107Geometry",(evidence/"E107Geometry.lean").read_bytes())
    for path,oid in packet["canonical_reductions"].items():
        data=(canonical/path).read_bytes()
        assert git_blob(data)==oid
        assert subprocess.check_output(["git","-C",str(canonical),"rev-parse","HEAD:"+path]).decode().strip()==oid
        mod=module_name(path);write(mod,data);originals.append(mod)
        sources[path]={"blob":oid,"sha256":digest(data),"commit":packet["canonical"]}
    for entry in sorted(packet["sources"],key=lambda r:(r["path"].startswith("proofs/"),r["path"])):
        path=entry["path"]; checkout=inputs/entry["worker"]
        assert subprocess.check_output(["git","-C",str(checkout),"rev-parse","HEAD"]).decode().strip()==entry["commit"]
        data=(checkout/entry["source"]).read_bytes()
        assert git_blob(data)==entry["blob"] and digest(data)==entry["sha256"]
        sources[path]=entry
        if path.startswith("reductions/"):
            write(module_name(path),data);continue
        src=data.decode()
        stem=Path(path).stem
        parent,hyp=stem.rsplit(".",1)
        binding="theorem OMA.solution : OMA.R_"+parent.replace(".","_")+"."+hyp+" :="
        assert src.count(binding)==1 and src.count("theorem OMA.solution")==1
        assert "_root_.W" not in src and "namespace _root_" not in src
        decl=entry["declaration"]; mod=entry["module"]
        if entry["worker"]=="w245":
            assert "open OMA.E107JoinedW245" in src
            wrapped=src.replace("theorem OMA.solution :", "theorem "+decl+" :",1)
        else:
            marker=src.index("namespace W93Sem")
            wrapped=src[:marker]+"namespace "+mod+"\n\n"+src[marker:].replace("theorem OMA.solution :","theorem closed :",1)+"\nend "+mod+"\n"
        wrapped+="\n#print axioms "+decl+"\n"
        if entry["worker"]=="w245":
            # Replay the public terminal tactic with the unused five-point witness removed.
            # Keep the original theorem above and audit both in the same Lean module.
            original_ns="OMA.E107JoinedW245Sub"+hyp[1:]
            marker="  intro g hp hno5 _ hno6 hbase hbranch hcut0 hcut1\n"
            assert src.count(marker)==1 and src.count("open "+original_ns+" in")==1
            tactic=src.split(marker,1)[1]
            assert tactic.startswith("  by_contra hnj\n")
            sig=("open "+original_ns+" in\n"
                 +"theorem OMA.noWitnessW245"+hyp+" (g : E107Geometry.Coloring 16) (hp : E107Geometry.Packet g)\n"
                 +"    (hno5 : ¬ E107Geometry.Mono g true 5) (hno6 : ¬ E107Geometry.Mono g false 6)\n"
                 +"    (hbase : E107Geometry.Base g) (hbranch : g 8 10 11 = true ∧ g 11 12 13 = false)\n"
                 +"    (hcut0 : g 10 11 12 = "+("true" if hyp in ("H3","H4") else "false")+")\n"
                 +"    (hcut1 : g 13 14 15 = "+("true" if hyp in ("H2","H4") else "false")+") :\n"
                 +"    E107Geometry.Joined g 4 4 ∨ E107Geometry.Joined g 5 3 := by\n  classical\n")
            wrapped="import E107Geometry\n"+wrapped+"\n"+sig+tactic+"\n#print axioms OMA.noWitnessW245"+hyp+"\n"
        write(mod,wrapped.encode())
    composite=(evidence/"Complete.lean").read_bytes()
    assert not re.search(rb"(?m)^\s*(?:axiom|sorry|admit)\b",composite)
    write("Complete",composite)
    write("ThreeSigns",(evidence/"ThreeSigns.lean").read_bytes())
    assert len(order)==23 and len(sources)==20
    manifest={"registered_target":packet["registered_target"],"modules":order,
              "source_files":sources,"canonical_modules":originals,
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
        orig=mod in manifest["canonical_modules"]
        cmd=[compiler,"-j1","-DautoImplicit=false"]+([] if orig else ["-DwarningAsError=true"])+["--json","--root="+str(staged),"-o",str(obj),str(source)]
        expected=re.findall(r"(?m)^#print axioms ([\w.]+)\s*$",source.read_text())
        if mod == "Complete":
            assert len(expected) == 5
        elif mod in ("E107Geometry","ThreeSigns"):
            assert len(expected) == (5 if mod=="E107Geometry" else 3)
        elif mod.startswith("Case"):
            assert len(expected) == (2 if mod.startswith("Case245_") else 1)
        log=out/(mod+".log")
        start=time.monotonic()
        with log.open("wb") as f:
            try:rc=subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT,timeout=3200).returncode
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
        record={"registered":manifest["registered_target"],"all_accepted":len(results)==len(manifest["modules"]) and all(v["accepted"] for v in results.values()),"modules":results}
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
