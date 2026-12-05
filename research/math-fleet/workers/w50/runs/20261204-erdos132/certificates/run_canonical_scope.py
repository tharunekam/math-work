"""Compile the finite classifier from ordinary source and preserve every imported kernel object."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

from check_compiled_sources import compile_files


FIXED = ["CoverageCore","CoverageRows","CoverageCatalogue","CoverageRooted","SignatureRows",
         "SignatureStep","CanonicalRestriction","CanonicalBlocks","CanonicalMasks","CanonicalMaskTransfer",
         "CanonicalOrderPlacement","CanonicalTable","CanonicalScope","CanonicalInterval"]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compile_set(roots, obj, names):
    paths = {name: next((r/(name+".lean") for r in roots if (r/(name+".lean")).is_file()),None) for name in names}
    missing = [name for name,path in paths.items() if not path]
    if missing:
        raise ValueError(f"missing ordinary source for {missing}")
    sources = obj.parent/(obj.name+"-source")
    sources.mkdir(parents=True,exist_ok=True)
    for name,path in paths.items():
        if path.resolve() != (sources/(name+".lean")).resolve():
            shutil.copyfile(path,sources/(name+".lean"))
    hashes = {name+".lean":sha(sources/(name+".lean")) for name in names}
    compile_files(shutil.which("lean"),sources,[obj.parent/"common"],obj,hashes,names)


def index_main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("mode",choices=["prepare","shard","join"]);ap.add_argument("work",type=Path)
    ap.add_argument("--index",type=int);a=ap.parse_args()
    work=a.work.resolve();work.mkdir(exist_ok=True,parents=True);src=Path(__file__).resolve().parent
    cert=src/"six-signature-certificate.json"
    if sha(cert)!="3b87e6f1fbe39278bf567fee88cf5d8b37a7caf0ea80c8b6b8b0932cf61833f0":
        raise ValueError("wrong selected-scope certificate")
    doc=json.loads(cert.read_bytes()); spec=json.loads((src/"canonical-classification-release.json").read_bytes())
    if spec["source_sha256"]!={name:sha(src/name) for name in spec["source_sha256"]}:
        raise ValueError("released input source hash mismatch")
    if a.mode != "join":
        for program,args in [
            ("emit_signature_replays.py",[cert,work/"roots"]),
            ("emit_canonical_masks.py",[src/"models.tsv",cert,work/"canonical"]),
            ("emit_canonical_transfers.py",[cert,work/"filters"])]:
            subprocess.run([sys.executable,str(src/program),*map(str,args)],check=True)
    roots=[src,work/"canonical",work/"filters",work/"roots"]
    if a.mode=="prepare":
        compile_set(roots,work/"common",FIXED)
        return
    if a.mode=="shard":
        if a.index not in range(6):
            raise ValueError("need a shard from 0 to 5")
        ids={base:i for i,base in enumerate(sorted(doc["filters"]))}
        rows=doc["records"][a.index::6]
        ordered=[f"CanonicalSix{r}" for r in range(5359+a.index,5470,6)]
        selected=sorted({ids[t["base"]] for r in rows for t in r["tests"]})
        ordered += [f"CanonicalFilter{i}" for i in selected]
        ordered += [f"SignatureReplay{r['root']}" for r in rows]
        ordered += [f"CanonicalRoot{r['root']}" for r in rows]
        out=work/f"batch{a.index}"
        compile_set(roots,out,ordered)
        receipt={"models":len(range(5359+a.index,5470,6)),"roots":[r["root"] for r in rows],
                 "source_sha256":{k+".lean":sha(work/(out.name+"-source")/(k+".lean")) for k in ordered},
                 "object_sha256":{f.name:sha(f) for pat in ["*.olean","*.olean.private","*.olean.server"] for f in sorted(out.glob(pat))}}
        (out/"kernel-manifest.json").write_text(json.dumps(receipt,indent=2)+"\n")
        return
    packs=[work/f"batch{i}" for i in range(6)]
    seen_models = set()
    seen_roots = set()
    for shard,folder in enumerate(packs):
        receipt=json.loads((folder/"kernel-manifest.json").read_text())
        for name,digest in receipt["object_sha256"].items():
            if sha(folder/name)!=digest:
                raise ValueError("restored object does not match its producing receipt: "+name)
        for name,digest in receipt["source_sha256"].items():
            if sha(work/(folder.name+"-source")/name)!=digest:
                raise ValueError("restored ordinary source does not match its producing receipt: "+name)
        seen_models.update(int(n[12:-5]) for n in receipt["source_sha256"] if n.startswith("CanonicalSix"))
        seen_roots.update(receipt["roots"])
    if seen_models!=set(range(5359,5470)) or seen_roots!={r["root"] for r in doc["records"]}:
        raise ValueError("sparse aggregate omits cases")
    index=work/"index-source";index.mkdir(exist_ok=True)
    imp=["CanonicalInterval"]+[f"CanonicalSix{i}" for i in sorted(seen_models)]+[f"CanonicalRoot{i}" for i in sorted(seen_roots)]
    lines=["module"]+["public import "+i for i in imp]+["public section","namespace Erdos132.Coverage.CanonicalComplete","open CanonicalInterval CanonicalScope Catalogue"]
    groups=[("model",5359,5469,"Model"),("six",5359,5469,"(fun i => Step 6 (codes i) 5470 5506)"),
            ("seven",5471,5506,"(fun i => Step 7 (codes i) 5507 5520)"),("eight",5507,5520,"(fun i => Step 8 (codes i) 5521 5524)")]
    def join(names):
        if len(names)==1:
            return names[0]
        k=len(names)//2
        return "(combine "+join(names[:k])+" "+join(names[k:])+")"
    for genre,lo,hi,predicate in groups:
        leaves=[]
        for i in range(lo,hi+1):
            name=genre+str(i);leaves.append(name)
            proved=f"CanonicalSix{i}.permits_of_placement" if genre=="model" else f"CanonicalRoot{i}.step"
            lines += [f"private theorem {name} : Range {predicate} {i} {i} :=",f"  atom {predicate} {i} (by decide) {proved}"]
        lines += [f"theorem {genre} : Range {predicate} {lo} {hi} :=", "  "+join(leaves)]
    lines+=["end Erdos132.Coverage.CanonicalComplete"]+["#print axioms Erdos132.Coverage.CanonicalComplete."+s[0] for s in groups]
    source=index/"CanonicalComplete.lean";source.write_text("\n".join(lines)+"\n")
    obj=work/"aggregate"
    compile_files(shutil.which("lean"),index,[work/"common"]+packs,obj,{source.name:sha(source)},[source.stem])
    export=work/"export"; export.mkdir(exist_ok=True)
    for folder in [work/"common"]+packs+[obj]:
        for pattern in ["*.olean","*.olean.private","*.olean.server"]:
            for f in folder.glob(pattern):
                dest=export/f.name
                if not dest.exists():
                    shutil.copyfile(f,dest)
    smoke=index/"CanonicalImport.lean"
    smoke.write_text("module\nimport CanonicalComplete\n"+"".join("#print axioms Erdos132.Coverage.CanonicalComplete."+g[0]+"\n" for g in groups))
    compile_files(shutil.which("lean"),index,[export],work/"clean",{smoke.name:sha(smoke)},[smoke.stem])
    output={"models":len(seen_models),"roots":len(seen_roots),"source_sha256":sha(source),
            "export_sha256":{f.name:sha(f) for f in sorted(export.iterdir())},
            "aggregate_receipt_sha256":sha(obj/"CanonicalComplete.checked.json"),
            "isolated_import_receipt_sha256":sha(work/"clean/CanonicalImport.checked.json")}
    (work/"canonical-completion.json").write_text(json.dumps(output,indent=2)+"\n")
    print("111 six-model placement proofs and 161 rooted extension classifiers certified; exit status 0",flush=True)


if __name__=="__main__":
    index_main()
