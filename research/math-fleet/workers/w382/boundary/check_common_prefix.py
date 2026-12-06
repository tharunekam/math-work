"""Prove the 45+23 split for a full population of physical 23-site suffixes."""
from bisect import bisect_left
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CENSUS = HERE.parent / "census"
sys.path.insert(0, str(CENSUS))
from forward_tables import lookup
from native_project import configure


def local_table(k):
    size = 1 << 23
    words = []
    for word in range(size):
        if word.bit_count() == k and not any(word & (word>>d) & (word>>(2*d)) & (word>>(3*d))
                                              for d in range(1, 8)):
            words.append(word)
    assert len(words) == {12:15584, 13:1186, 14:12}[k]
    return words


def make_capacity():
    cap = bytearray(4096)
    for v in range(4096):
        if not any(v & (v>>d) & (v>>(2*d)) & (v>>(3*d)) for d in (1,2,3)):
            cap[v] = v.bit_count()
    for j in range(12):
        for v in range(4096):
            if v & (1<<j):
                cap[v] = max(cap[v], cap[v^(1<<j)])
    return cap


def run(build, prior, exe, k):
    words = local_table(k)
    target = {14:19, 13:21, 12:22}[k]
    expected = json.loads((HERE/"matrix/common-sites-68.json").read_bytes())["strengthened"][f"{k}/12"]["nodes"]
    subprocess.run([sys.executable, str(CENSUS/"check_mask_capacity.py"), str(build), str(prior), str(exe), "12"], check=True)
    stock, version, restore = configure(build,prior,exe)
    roots = [HERE,CENSUS]+[HERE.parent/d for d in ("lean","forest","unit","extrema","affine","joins","halves")]
    copied = set()
    def copy(name):
        if name=="Std" or name in stock.BASE or name in copied or (build/(name+".olean")).is_file():
            return
        copied.add(name)
        src=next(d/(name+".lean") for d in roots if (d/(name+".lean")).is_file())
        shutil.copyfile(src,build/(name+".lean"))
        for child in stock.imports(src):
            copy(child)
    for name in ["ScoredMatrix","RangeTable"]:
        copy(name)
        restore(name)
    shutil.copyfile(HERE/"TwelveScore.lean",build/"TwelveScore.lean")
    stock.kernel(build,"TwelveScore")
    cap = make_capacity()
    space=f"Erdos142Interval90.CrossingMatrix.Suffix{k}"
    stem=f"CommonSuffix{k}"
    score="Erdos142Interval90.TwelveScore.weight"
    def kernel(name,deps,lines):
        src=["import "+m for m in deps]+["","namespace "+space,
            "open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.CrossingMatrix",
            "open Erdos142Interval90.TwoBlockCensus Erdos142Interval90.TruthColumns",
            "set_option maxHeartbeats 0","set_option maxRecDepth 262144",""]+lines+["","end "+space,""]
        (build/(name+".lean")).write_text("\n".join(src),encoding="utf-8",newline="\n")
        stock.kernel(build,name)
        return name
    def structure(low,span,first,last):
        if first==last:
            return "(.page [])"
        if span<=2048:
            return "(.page ["+",".join(str(w-low) for w in words[first:last])+"])"
        half=span//2
        cut=bisect_left(words,low+half,first,last)
        return f"(.split {half} {structure(low,half,first,cut)} {structure(low+half,half,cut,last)})"
    tables=[]
    defs=[]
    for page in range(32):
        low=page*(1<<18)
        name=f"tablePage{page}"
        defs.append(name)
        body=structure(low,1<<18,bisect_left(words,low),bisect_left(words,low+(1<<18)))
        tables.append(kernel(stem+f"Page{page}",["RangeTable"],[f"def {name} : RangeTable := {body}"]))
    def join(labels,width):
        if len(labels)==1:
            return labels[0]
        mid=len(labels)//2
        return f"(.split {mid*width} {join(labels[:mid],width)} {join(labels[mid:],width)})"
    tablemod=kernel(stem+"Table",tables,[
        "def table : RangeTable := "+join(defs,1<<18),
        f"theorem allMasks : validMasks 23 {k} &&& table.bits = validMasks 23 {k} := by decide +kernel"])
    domain=(1<<len(words))-1
    cols=[sum(((w>>j)&1)<<i for i,w in enumerate(words)) for j in range(45)]
    rules=[[] for _ in range(45)]
    terms=[[] for _ in range(45)]
    for a in range(45):
        for d in range(1,30):
            ps=[a+i*d for i in range(4)]
            if not 45<=ps[-1]<90:
                continue
            required=sum(1<<p for p in ps if p<45)
            bad=domain
            for p in ps:
                if p>=45:
                    bad &= cols[p-45]
            if bad:
                rules[a].append((required,bad))
                terms[a].append(f"(Row.cut ⟨{a},{d},by decide,by decide⟩ enc {required} {hex(bad)} "
                                "(by decide +kernel) (by decide +kernel))")
    ebase=kernel(stem+"Encoding",[tablemod,"ScoredMatrix","TwelveScore"],[
        f"def enc : Encoding := ⟨{len(words)},{hex(domain)},fun j => "+lookup("j",[hex(v) for v in cols])+"⟩",
        "theorem enumerated : enc.verify 0 (table.words 0) = true := by decide +kernel"])
    rulemods=[]
    for p in range(0,45,5):
        rulemods.append(kernel(stem+f"Rows{p}",[ebase],[
            f"def rows{j} : List (Cut enc) := ["+",\n".join(terms[j])+"]" for j in range(p,p+5)]))
    base=kernel(stem+"Base",rulemods,["def rows (j : Nat) : List (Cut enc) := if j<45 then "+
               lookup("j",[f"rows{i}" for i in range(45)])+" else []"])

    @lru_cache(maxsize=8192)
    def shared(c):
        return sum(1<<(j+45) for j in range(45) if c & cols[j] == c)
    visited=0
    def visit(state):
        nonlocal visited
        n,p,b,need,c,fresh=state
        visited+=1
        if c==0:
            return 1,None
        assert need>0
        v=b
        if fresh:
            fixed=p|shared(c)
            for d in range(1,30):
                v |= (fixed>>d)&(fixed>>(2*d))&(fixed>>(3*d))
        possible=((1<<n)-1)&~v
        room=sum(cap[(possible>>j)&4095] for j in range(0,n,12))
        if room<need:
            return 1,None
        j=n-1
        children=[(j,p,v,need,c,False)]
        if not v & (1<<j):
            active=p|(1<<j)
            live=c
            for required,bad in rules[j]:
                if active & required == required:
                    live &= ~bad
            children.append((j,active,v,need-1,live,True))
        total=1
        records=[]
        for child in children:
            count,sub=visit(child)
            records.append((child,sub))
            total+=count
        return total,(v,records) if total>1024 else None

    initial=(45,0,0,target,domain,True)
    count,trace=visit(initial)
    assert count==visited==expected, (count,expected)
    leaves=[]
    joins=[]
    def prop(state):
        n,p,b,need,c,fresh=state
        return f"search {score} enc rows {n} {p} {b} {need} {hex(c)} {str(fresh).lower()} = false"
    def render(state,tree):
        if tree is None:
            name=f"ground{len(leaves)}"
            leaves.append(f"theorem {name} : {prop(state)} := by decide +kernel")
            return name
        v,branch=tree
        labels=[render(child,childtree) for child,childtree in branch]
        n,p,b,need,c,fresh=state
        args=(f"(score := {score}) (e := enc) (rows := rows) (n := {n-1}) (p := {p}) (b := {b}) "
              f"(k := {need-1}) (c := {hex(c)}) (v := {v}) (fresh := {str(fresh).lower()})")
        close=(f"join_omitted {args} (by decide +kernel) (by decide +kernel) {labels[0]}" if len(labels)==1
               else f"join_search {args} (by decide +kernel) {labels[0]} {labels[1]}")
        name=f"node{len(joins)}"
        joins.append((name,prop(state),close))
        return name
    last=render(initial,trace)
    def ground(i):
        return kernel(stem+f"Ground{i//8}",[base],leaves[i:i+8])
    with ThreadPoolExecutor(max_workers=2) as pool:
        deps=list(pool.map(ground,range(0,len(leaves),8)))
    # Join modules follow postorder. A root imports the pages of negative
    # kernel reductions once, and each subsequent module imports its predecessor.
    previous=kernel(stem+"Ground",deps,[])
    for step in range(0,len(joins),80):
        lines=[f"theorem {name} : {statement} := {term}" for name,statement,term in joins[step:step+80]]
        previous=kernel(stem+f"Join{step//80}",[previous],lines)
    root=kernel(stem+"Complete",[previous],[
        f"theorem original {{s : Nat → Bool}} (free : Free s 90) (population : count s 45 23 = {k}) : count s 0 45 < {target} := by",
        "  have member := segment_member free (by decide : 45+23 ≤ 90) population table allMasks",
        f"  apply from_prefix free enc {target} _ (enc.of_verified _ 0 enumerated member)",
        f"  intro t legal rep",f"  exact search_upper legal {score} Erdos142Interval90.TwelveScore.valid enc rows rep {target} {last}"])
    ax=stock.audit(build,stem+"Audit",[(root,space+".original"),("ScoredMatrix","Erdos142Interval90.CrossingMatrix.search_complete")])
    receipt=dict(population=k,physical_words=len(words),states=visited,negative_reductions=len(leaves),joins=len(joins),
                 worker=os.environ["GITHUB_SHA"],compiler=version,run=os.environ["GITHUB_RUN_ID"],axioms=ax,exit_status=0)
    (build/f"common-suffix-{k}.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps(receipt),flush=True)

if __name__=="__main__":
    run(*(Path(p).resolve() for p in sys.argv[1:4]),int(sys.argv[4]))
