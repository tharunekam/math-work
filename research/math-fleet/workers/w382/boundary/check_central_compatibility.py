"""Compile physical 90-site witnesses for every allowed free central word."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import sys

from check_three_sites import HERE
from native_project import configure
from forward_tables import lookup

def verify(build, prior, exe, width):
    record=json.loads((HERE/f"matrix/central-compatibility/{width}.json").read_bytes())
    maximal=record["maximal"]
    assert width==record["width"] and record["left_demand"]==20
    excluded={r["core"] for r in record["minimal"]}
    assert len(excluded)==len(record["minimal"])
    stock,compiler,restore=configure(build,prior,exe)
    for folder,name in [("lean","TruthColumns"),("lean","TruthSelections"),("boundary","PackedFree"),
                        ("boundary","CentralCompatibility")]:
        shutil.copyfile(HERE.parent/folder/(name+".lean"),build/(name+".lean"))
    restore("CentralCompatibility")
    space=f"Erdos142Interval90.CentralCompatibility.Width{width}"
    stem=f"CentralWindow{width}"
    def module(name, deps, lines):
        src=["import "+d for d in deps]+["","namespace "+space,
            "open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.CentralCompatibility",
            "set_option maxRecDepth 131072","set_option maxHeartbeats 0",""]+lines+["","end "+space,""]
        (build/(name+".lean")).write_text("\n".join(src),encoding="utf-8",newline="\n")
        stock.kernel(build,name)
        return name
    # Every upward closure of an obstruction is excepted. The separate exclusion
    # proof must supply the negative direction; this job supplies all positive witnesses.
    all_bad=[]
    picks=[]
    compatible=0
    for w in range(2**width):
        free=not any(w & (w>>d) & (w>>(2*d)) & (w>>(3*d)) for d in range(1,(width+2)//3))
        if not free:
            picks.append(0)
            continue
        matches=[r for r in maximal if w&r["word"]==w]
        blocked=any(w&c==c for c in excluded)
        assert blocked != bool(matches)
        if blocked:
            all_bad.append(w)
            picks.append(0)
        else:
            l=matches[0]["left"]
            board=l+(w<<45)
            assert l.bit_count()==20 and l<2**45 and not any(board & (board>>d) & (board>>(2*d)) & (board>>(3*d)) for d in range(1,30))
            picks.append(l)
            compatible+=1
    assert compatible==sum(r["compatible"] for r in record["counts"].values())
    base=module(stem+"Data",["CentralCompatibility"],[f"def exceptions : List Nat := {all_bad}"])
    page_size=32
    def page(a):
        data=picks[a:a+page_size]
        key=f"leftAt{a}"
        binder="_i" if len(set(data))==1 else "i"
        lines=[f"private def {key} ({binder} : Nat) : Nat := "+lookup(binder,list(map(str,data))),
               f"theorem p{a} : Page {width} exceptions {a} {a+len(data)} :=",
               f"  of_page (a:={a}) (n:={len(data)}) {key} (by decide +kernel)"]
        return module(stem+"P"+str(a),[base],lines),f"p{a}",a,a+len(data)
    with ThreadPoolExecutor(max_workers=3) as pool:
        pages=list(pool.map(page,range(0,len(picks),page_size)))
    def merge(entries,lines):
        if len(entries)==1:
            return entries[0][1:]
        k=len(entries)//2
        l,a,b=merge(entries[:k],lines); r,b2,c=merge(entries[k:],lines)
        assert b==b2
        tag=f"range{a}_{c}"
        lines.append(f"private theorem {tag} : Page {width} exceptions {a} {c} := Page.join {l} {r}")
        return tag,a,c
    lines=[]
    all_pages,lo,hi=merge(pages,lines)
    assert (lo,hi)==(0,2**width)
    lines += [f"theorem realized {{w : Nat}} (inside : w < 2^{width})",
              f"    (free : Erdos142Interval90.PackedFree.check {width} w = true) (permitted : w ∉ exceptions) :",
              "    Realizes w := "+all_pages+" w (Nat.zero_le w) inside free permitted",
              f"theorem exception_count : exceptions.length = {len(all_bad)} := by decide +kernel"]
    end=module(stem+"Complete",[m for m,_,_,_ in pages],lines)
    ax=stock.audit(build,stem+"Audit",[(end,space+".realized"),(end,space+".exception_count")])
    rec=dict(worker=os.environ["GITHUB_SHA"],run=os.environ["GITHUB_RUN_ID"],compiler=compiler,
             width=width,total_words=len(picks),realizable=compatible,exceptions=len(all_bad),
             maximal_physical_witnesses=len(maximal),pages=len(pages),axioms=ax,exit_status=0)
    (build/(stem+"-receipt.json")).write_text(json.dumps(rec,indent=2)+"\n")
    print(json.dumps(rec),flush=True)

if __name__=="__main__":
    verify(*(Path(p).resolve() for p in sys.argv[1:4]),int(sys.argv[4]))
