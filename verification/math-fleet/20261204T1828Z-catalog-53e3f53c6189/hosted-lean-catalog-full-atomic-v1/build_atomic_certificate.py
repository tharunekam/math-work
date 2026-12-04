#!/usr/bin/env python3
"""Emit all 19,836 individually kernel-checked steps and balanced compositions."""
import argparse, hashlib, importlib.util, json, subprocess, sys
from pathlib import Path
BASE="08a75da3d5a2ef58f2d72931063634e9514764c9db260814d472e9e5d3d98a49"
NS="Packing35.CatalogRupReview"
CORE="Packing35.CatalogRupCore"
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def compose(parts):
    assert parts
    if len(parts)==1:return parts[0]["theorem"]
    split=len(parts)//2;left,right=parts[:split],parts[split:]
    return "("+CORE+".scan_append (a := %d) (k := %d) (l := %d) %s %s)"%(
        parts[0]["dense_start"],sum(x["count"] for x in left),sum(x["count"] for x in right),
        compose(left),compose(right))
def main():
    p=argparse.ArgumentParser()
    p.add_argument("--archive",type=Path,required=True)
    p.add_argument("--output",type=Path,required=True)
    a=p.parse_args()
    base=Path(__file__).resolve().with_name("build_certificate.py")
    assert sha(base)==BASE,"Base emitter changed"
    subprocess.run([sys.executable,"-I",str(base),"--archive",str(a.archive),
        "--output",str(a.output),"--mode","probes"],check=True,timeout=90)
    spec=importlib.util.spec_from_file_location("fixed_emitter",base)
    mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
    _,hints,original=mod.inputs(a.archive)
    path=a.output/"GENERATION.json";g=json.loads(path.read_text())
    groups=[]
    def write(name,source):
        target=a.output/(name+".lean");target.write_text(source)
        g["files"][target.name]={"bytes":target.stat().st_size,"sha256":sha(target)}
        g["ordered_modules"].append(name)
    for number,start in enumerate(range(0,19836,256)):
        count=min(256,19836-start);name="CatalogAtomicGroup%03d"%number
        source="import CatalogDatabase35\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 1000000000\nnamespace "+NS+"\n"
        parts=[]
        for i in range(start,start+count):
            decl="atomic_step_%05d"%i
            source+=("theorem "+decl+" : "+CORE+".scan "
                "(step catalogDB catalogHints) %d 1 = true := by\n  decide +kernel\n"
                "#print axioms "%(56519+i)+decl+"\n")
            g["required_reports"].append(NS+"."+decl)
            parts.append({"theorem":decl,"dense_start":56519+i,"count":1})
        summary="atomic_group_%03d"%number
        source+=("theorem "+summary+" : "+CORE+".scan "
            "(step catalogDB catalogHints) %d %d = true := by\n  exact "%(56519+start,count)+
            compose(parts)+"\n#print axioms "+summary+"\nend "+NS+"\n")
        g["required_reports"].append(NS+"."+summary)
        write(name,source)
        groups.append({"module":name,"number":number,"start":start,"dense_start":56519+start,
            "count":count,"hints":sum(map(len,hints[start:start+count])),
            "original_first":original[start],"original_last":original[start+count-1],
            "theorem":summary,"declaration_count":count+1})
    assert len(groups)==78 and sum(c["count"] for c in groups)==19836
    assert sum(c["hints"] for c in groups)==1183030
    pilot=max(groups,key=lambda x:x["hints"])
    assert (pilot["module"],pilot["start"],pilot["count"],pilot["hints"])==(
        "CatalogAtomicGroup064",16384,256,35674)
    final="".join("import "+x["module"]+"\n" for x in groups)
    final+="set_option maxRecDepth 1000000\nset_option maxHeartbeats 1000000000\nnamespace "+NS+"\n"
    final+=("theorem catalog_refutation : "+CORE+".Impossible catalogDB 56519 := by\n"
        "  apply impossible (hints := catalogHints) (count := 19836)\n"
        "  · exact "+compose(groups)+"\n  · decide +kernel\n  · decide\n"
        "#print axioms catalog_refutation\nend "+NS+"\n")
    write("CatalogAtomicRefutation35",final)
    g["required_reports"].append(NS+".catalog_refutation")
    g.update(mode="all_individual_steps",groups=groups,pilot=pilot,
        individual_step_theorems=19836,group_summary_theorems=78,final_theorems=1,
        generated_new_theorems=19915,base_generator_sha256=BASE,atomic_generator_sha256=sha(__file__))
    path.write_text(json.dumps(g,indent=2)+"\n")
    print(json.dumps({"mode":g["mode"],"modules":len(g["ordered_modules"]),"new_theorems":19915,
        "group_count":78,"positive_additions":19836,"pilot":pilot,"kernel_checked":False}))
if __name__=="__main__":main()
