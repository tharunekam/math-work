"""Compile a bound on each original right half in the full root-screened class."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
CENSUS=ROOT/"census"
sys.path.insert(0,str(CENSUS))
from native_project import configure


def balanced(values, join):
    if len(values)==1:
        return values[0]
    half=len(values)//2
    return join(balanced(values[:half],join),balanced(values[half:],join))


def run(build,prior,exe,k):
    stock,version,restore=configure(build,prior,exe)
    manifest=json.loads((HERE/"matrix/root-twelve.json").read_bytes())[str(k)]
    binary=build/f"right-{k}.u64le"
    subprocess.run(["node",str(HERE/"emit_root_twelve.mjs"),str(k),str(binary)],check=True)
    raw=binary.read_bytes()
    assert len(raw)==8*manifest["selected"] and hashlib.sha256(raw).hexdigest()==manifest["sorted_u64le_sha256"]
    words=[w for w, in struct.iter_unpack("<Q",raw)]
    assert all(a<b for a,b in zip(words,words[1:])) and all(w.bit_count()==k for w in words)
    subprocess.run([sys.executable,str(CENSUS/"check_mask_capacity.py"),str(build),str(prior),str(exe),"12"],check=True)
    folders=[HERE,CENSUS]+[ROOT/x for x in ("lean","forest","unit","extrema","affine","joins","halves")]
    ready=set()
    def install(name):
        if name=="Std" or name in stock.BASE or name in ready or (build/(name+".olean")).is_file():
            return
        ready.add(name)
        src=next(p/(name+".lean") for p in folders if (p/(name+".lean")).is_file())
        shutil.copyfile(src,build/(name+".lean"))
        for dep in stock.imports(src):
            install(dep)
    install("RightOnly")
    restore("RightOnly")
    space=f"Erdos142Interval90.CrossingMatrix.RootTwelve{k}"
    stem=f"RootTwelve{k}"
    def kernel(name,deps,lines):
        body=["import "+d for d in deps]+["","namespace "+space,
              "open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.CrossingMatrix",
              "set_option maxHeartbeats 0","set_option maxRecDepth 131072",""]+lines+["","end "+space,""]
        (build/(name+".lean")).write_text("\n".join(body),encoding="utf-8",newline="\n")
        stock.kernel(build,name)
        return name
    def page(start):
        lines=[]; labels=[]
        for i in range(start,min(start+256,len(words)),32):
            label=f"part{i//32}";labels.append(label)
            lines+=[f"def {label} : List Nat := "+str(words[i:i+32]),
                    f"theorem {label}OK : {label}.all passed = true := by decide +kernel"]
        label=f"page{start//256}"
        lines+=[f"def {label} : List Nat := "+balanced(labels,lambda a,b:f"({a} ++ {b})"),
                f"theorem {label}OK : {label}.all passed = true := by",
                f"  unfold {label}",
                ("  exact "+labels[0]+"OK" if len(labels)==1 else
                 "  simp only [List.all_append, "+", ".join(x+"OK" for x in labels)+", Bool.and_self]")]
        return label,kernel(stem+label,["RightOnly"],lines)
    with ThreadPoolExecutor(max_workers=2) as pool:
        values=list(pool.map(page,range(0,len(words),256)))
    labels,deps=map(list,zip(*values))
    lines=["def originalWords : List Nat := "+balanced(labels,lambda a,b:f"({a} ++ {b})"),
           "theorem checked : originalWords.all passed = true := by",
           "  unfold originalWords",
           "  simp only [List.all_append, "+", ".join(x+"OK" for x in labels)+", Bool.and_self]",
           "theorem upper {s : Nat → Bool} (free : Free s 90) (member : mask s 45 45 ∈ originalWords) :",
           "    count s 0 90 ≤ 40 := total_of_passed free checked member"]
    root=kernel(stem+"Complete",deps,lines)
    ax=stock.audit(build,stem+"Audit",[(root,space+".checked"),(root,space+".upper"),
        ("RightOnly","Erdos142Interval90.CrossingMatrix.right_score")])
    receipt=dict(worker=os.environ["GITHUB_SHA"],run=os.environ["GITHUB_RUN_ID"],compiler=version,
                 original=manifest,physical_words=len(words),page_modules=len(deps),axioms=ax,exit_status=0)
    (build/(stem+".receipt.json")).write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps(receipt),flush=True)

if __name__=="__main__":
    run(*(Path(p).resolve() for p in sys.argv[1:4]),int(sys.argv[4]))
