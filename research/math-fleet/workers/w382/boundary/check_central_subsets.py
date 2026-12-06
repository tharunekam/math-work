"""Check maximal physical witnesses once and all submask assignments by balanced lookup."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import sys

from check_three_sites import HERE
from forward_tables import lookup
from native_project import configure

def verify(build,prior,exe,width):
    data=json.loads((HERE/f"matrix/central-compatibility/{width}.json").read_bytes())
    maximum=data["maximal"]
    size=2**width
    supplied=[-1]*size
    for i,row in enumerate(maximum):
        word=row["word"]
        assert word<size and row["left"].bit_count()==20 and row["left"]<2**45
        x=word
        while True:
            if supplied[x]<0:
                supplied[x]=i
            if x==0:
                break
            x=(x-1)&word
    negative=bytearray(size)
    for row in data["minimal"]:
        core=row["core"]
        extras=size-1-core
        x=extras
        while True:
            negative[x|core]=1
            if x==0:
                break
            x=(x-1)&extras
    allowed=0
    excluded=[]
    for w in range(size):
        free=not any(w & (w>>d) & (w>>(2*d)) & (w>>(3*d)) for d in range(1,(width+2)//3))
        if not free:
            assert supplied[w]<0
            continue
        assert (supplied[w]>=0)+negative[w] == 1
        if negative[w]:
            excluded.append(w)
        else:
            allowed+=1
    assert sum(row["compatible"] for row in data["counts"].values())==allowed
    stock,compiler,restore=configure(build,prior,exe)
    for folder,module in [("lean","TruthColumns"),("lean","TruthSelections"),("boundary","PackedFree"),
                          ("boundary","CentralCompatibility"),("boundary","CentralSubsets")]:
        shutil.copyfile(HERE.parent/folder/(module+".lean"),build/(module+".lean"))
    restore("CentralSubsets")
    prefix=f"CentralSub{width}"
    space=f"Erdos142Interval90.CentralCompatibility.Sub{width}"
    def kernel(name,imports,lines):
        header=["import "+m for m in imports]+["","namespace "+space,
            "open Erdos142Interval90.CentralCompatibility","set_option maxRecDepth 131072","set_option maxHeartbeats 0",""]
        (build/(name+".lean")).write_text("\n".join(header+lines+["","end "+space,""]),
                                          encoding="utf-8",newline="\n")
        stock.kernel(build,name)
        return name
    def tree(rows,join):
        if len(rows)==1:
            return rows[0]
        mid=len(rows)//2
        return join(tree(rows[:mid],join),tree(rows[mid:],join))
    def combine(x,y):
        a,_,first=x; b,stop,last=y
        return a,stop,f"(Family.join {b} {first} {last})"
    def leaf_page(start):
        rows=maximum[start:start+16]
        lines=[]
        cases=[]
        for i,r in enumerate(rows,start):
            label=f"m{i}"
            lines.append(f"private def {label} : Family := Family.leaf {r['word']} {r['left']} (by decide +kernel)")
            cases.append((i,i+1,label))
        a,b,term=tree(cases,combine)
        label=f"pool{a}"
        name=kernel(prefix+"Leaf"+str(a),["CentralSubsets"],lines+[f"def {label} : Family := {term}"])
        return name,(a,b,label)
    with ThreadPoolExecutor(max_workers=3) as pool:
        leaves=list(pool.map(leaf_page,range(0,len(maximum),16)))
    a,b,term=tree([r for _,r in leaves],combine)
    assert (a,b)==(0,len(maximum))
    bitmap=sum(1<<w for w in excluded)
    base=kernel(prefix+"Tree",[name for name,_ in leaves],
        [f"def witnesses : Family := {term}",f"def forbidden : Nat := {hex(bitmap)}"])
    chunk=128
    def page(first):
        dest=[max(0,i) for i in supplied[first:first+chunk]]
        label=f"at{first}"
        lines=[f"private def pick{first} (i : Nat) : Nat := "+lookup("i",list(map(str,dest))),
               f"theorem {label} : Covered {width} forbidden {first} {first+len(dest)} :=",
               f"  checked_slice (a:={first}) (n:={len(dest)}) witnesses pick{first} (by decide +kernel)"]
        return kernel(prefix+f"Range{first}",[base],lines),(first,first+len(dest),label)
    with ThreadPoolExecutor(max_workers=3) as pool:
        pages=list(pool.map(page,range(0,size,chunk)))
    def join(x,y):
        a,b,left=x; c,d,right=y
        assert b==c
        return a,d,f"(Covered.join {left} {right})"
    a,b,whole=tree([r for _,r in pages],join)
    assert (a,b)==(0,size)
    end=kernel(prefix+"Complete",[name for name,_ in pages],[
        f"theorem all_words : Covered {width} forbidden 0 {size} := {whole}",
        f"theorem realized {{w : Nat}} (inside : w<2^{width})",
        f"    (legal : Erdos142Interval90.PackedFree.check {width} w = true) (clear : forbidden.testBit w = false) :",
        "    Realizes w := all_words w (Nat.zero_le w) inside (Nat.lt_of_lt_of_le inside (by decide)) legal clear"])
    ax=stock.audit(build,prefix+"Audit",[(end,space+".realized"),(end,space+".all_words"),
                  ("CentralSubsets","Erdos142Interval90.CentralCompatibility.Realizes.subset")])
    report=dict(worker=os.environ["GITHUB_SHA"],run=os.environ["GITHUB_RUN_ID"],compiler=compiler,
                width=width,all_words=size,checked_witnesses=len(maximum),legal_compatible=allowed,
                other_legal_masks=len(excluded),ground_ranges=len(pages),axioms=ax,exit_status=0)
    (build/(prefix+"-receipt.json")).write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report),flush=True)
if __name__=="__main__":
    verify(*(Path(p).resolve() for p in sys.argv[1:4]),int(sys.argv[4]))
