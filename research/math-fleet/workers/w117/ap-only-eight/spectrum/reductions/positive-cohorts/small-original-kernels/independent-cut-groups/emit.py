"""Emit independent ordinary Lean proofs for intervals of an authenticated AP-cut DAG."""
import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def git(p):
    b=p.read_bytes()
    return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()

def packed(words):
    values=[]
    for k in range(0,len(words),64):
        v=1
        for w in reversed(words[k:k+64]):v=v*8192+w
        values.append(hex(v))
    return "["+",".join(values)+"]"

def seq(xs):
    return "["+",".join(map(str,xs))+"]"

def nested(items):
    return "⟨"+", ".join([*items,"trivial"])+"⟩" if items else "trivial"

def run():
    arg=argparse.ArgumentParser()
    arg.add_argument("producer",type=Path)
    arg.add_argument("header",type=Path)
    arg.add_argument("raw",type=Path)
    arg.add_argument("out",type=Path)
    arg.add_argument("--block",type=int,default=90)
    a=arg.parse_args()
    a.out.mkdir(exist_ok=True,parents=True)
    header=json.loads(a.header.read_text())
    assert git(a.producer/"emit_signed.py")=="97cc51136c381020dba30a3278ed91240666d3f2"
    assert git(a.producer/"Canonical.lean.in")=="ea0daeab8b320d234394ee2cd64e09188cc6a8a1"
    assert sha(a.raw)==header["sha256"] and a.raw.stat().st_size==header["words"]*2
    assert a.block>=1
    prefix=header["module"]
    assert re.fullmatch(r"CanonicalCase[0-9]+Choice[0-9]+",prefix)
    scope="GreenHitting."+prefix
    emitter=(a.producer/"emit_signed.py").read_text()
    before,marker,_=emitter.partition("def ns(xs):")
    assert marker and "root=emit(visit(rs,bs,0)).idx" in before
    vars={"__name__":"__main__","__file__":str(a.producer/"emit_signed.py")}
    previous=sys.argv
    try:
        sys.argv=["emit_signed.py",str(a.raw),str(a.out/"scratch"),"--guard",str(a.header),
                  "--limit","180","--expected-sha",header["sha256"],"--shards","1"]
        exec(compile(before,str(a.producer/"emit_signed.py"),"exec"),vars)
    finally:sys.argv=previous
    chunks,root=vars["chunks"],vars["root"]
    assert vars["index"]==header["words"] and max(vars["emitted_heights"])<=19
    assert sum(len(code)-len(deps) for state,code,deps in chunks)==header["words"]
    n=(len(chunks)+a.block-1)//a.block
    inward=[set() for _ in range(n)]
    outward=[set() for _ in range(n)]
    for i,(_,_,deps) in enumerate(chunks):
        for j in deps:
            assert j<i
            if j//a.block!=i//a.block:
                inward[i//a.block].add(j)
                outward[j//a.block].add(j)
    outward[root//a.block].add(root)
    numerical=[]
    links=[]
    block_ns=lambda i:"B"+str(i).zfill(4)
    name=lambda i:prefix+block_ns(i)
    header_src="set_option maxHeartbeats 160000000\nset_option maxRecDepth 200000\n"
    def emit(module,lines):
        (a.out/(module+".lean")).write_text("\n".join(lines)+"\n")
    for k in range(n):
        lo=k*a.block
        hi=min((k+1)*a.block,len(chunks))
        bs=block_ns(k)
        enters=sorted(inward[k])
        leaves=sorted(outward[k])
        assert leaves
        numerical.append(name(k))
        num=["import PureCut","namespace "+scope+"."+bs,header_src]
        for i in enters+list(range(lo,hi)):
            ((red,blue),_,_)=chunks[i]
            num.append(f"def s{i} : State := ⟨{seq(red)},{hex(blue)}⟩")
        num.append("def inputs : List State := "+seq("s"+str(i) for i in enters))
        num.append("def outputs : List State := "+seq("s"+str(i) for i in leaves))
        num.append("theorem solve {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) ("+("input" if enters else "_input")+" : AllBad f inputs) : AllBad f outputs := by")
        if enters:
            num.append("  rcases input with ⟨"+", ".join(["p"+str(i) for i in enters]+["_"])+"⟩")
        for i in range(lo,hi):
            _,code,deps=chunks[i]
            num.extend([f"  have p{i} : ¬ (s{i}.OK f) :=",
                        "    refuteChunk s"+str(i)+" "+seq("s"+str(j) for j in deps)+" "+packed(code)+" (by decide +kernel) hn hp "+nested(["p"+str(j) for j in deps])])
        num.append("  exact "+nested(["p"+str(i) for i in leaves]))
        num.extend(["end "+scope+"."+bs,"#print axioms "+scope+"."+bs+".solve"])
        emit(name(k),num)
        ln=name(k)+"Link";links.append(ln)
        dependencies=sorted({i//a.block for i in enters})
        link=["import "+name(k),*["import "+name(i)+"Link" for i in dependencies],
              "namespace "+scope+"."+bs,header_src,
              "theorem closed {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : AllBad f outputs :=",
              "  solve hn hp "+nested(["("+scope+"."+block_ns(i//a.block)+".p"+str(i)+" hn hp)" for i in enters])]
        for j,i in enumerate(leaves):
            link.extend([f"theorem p{i} {{f : Nat → Bool}} (hn : NoTriple f) (hp : HasEdges f) : ¬ (s{i}.OK f) :=",
                         "  (closed hn hp)"+".2"*j+".1"])
        link.extend(["end "+scope+"."+bs,"#print axioms "+scope+"."+bs+".closed"])
        emit(ln,link)
    rs=[x-1 for x in header["guard"] if x>0]
    blue=[-x-1 for x in header["guard"] if x<0]
    bn=block_ns(root//a.block)
    nn=prefix+"Numerical"
    emit(nn,["import SignedOfCut","import "+links[root//a.block],"namespace "+scope,header_src,
             "def seed : List Nat := "+seq(rs),"def blueSeed : List Nat := "+seq(blue),
             "theorem signedNumerical {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) (hi : initial.OK f)",
             "    (hr : ∀ x ∈ seed, f x = true) : ∃ y ∈ blueSeed, f y = true := by",
             f"  exact signedOfCut hn hi {bn}.s{root} seed blueSeed (by decide +kernel) ({bn}.p{root} hn hp) hr",
             "end "+scope,"#print axioms "+scope+".signedNumerical"])
    binder=(a.producer/"Canonical.lean.in").read_text().split("private theorem transfer")[0]
    binder=binder.replace("GUARD",seq("("+str(abs(g)-1)+","+("true" if g>0 else "false")+")" for g in header["guard"]))
    en=prefix+"Original"
    emit(en,["import "+nn,"import OriginalBridge","import HistoricalCover","namespace "+scope,binder,"end "+scope,"#print axioms "+scope+".signedOriginal"])
    modules=numerical+links+[nn,en]
    receipt={"module":prefix,"guard":header["guard"],"raw_sha256":header["sha256"],"words":header["words"],
             "cuts":len(chunks),"root":root,"group_length":a.block,"independent_groups":numerical,"links":links,
             "boundary_states":sum(map(len,outward)),"maximum_chunk_height":max(vars["emitted_heights"]),
             "maximum_group_inputs":max(map(len,inward)),"modules":modules,
             "source_sha256":{m:sha(a.out/(m+".lean")) for m in modules}}
    (a.out/(prefix+"-sources.json")).write_text(json.dumps(receipt,indent=2)+"\n")
    print("ORDINARY_BLOCK_SOURCE",prefix,header["words"],len(chunks),len(numerical),receipt["boundary_states"],flush=True)

if __name__=="__main__":
    run()
