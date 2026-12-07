"""Build a static three-choice lookup for the entire normalized six-site catalogue.

Each lookup compares the stored key itself in at most three slots. The Lean
certificate separately verifies that every relabelling of an input template
is recognized. No hashing assumption enters the mathematical argument.
"""
from __future__ import annotations

import hashlib
import itertools
import json
from pathlib import Path
import sys


def normalize(word):
    names={}
    result=0
    for c in word:
        if c not in names:
            names[c]=len(names)
        result=4*result+names[c]
    return result


def words(rows):
    edges=list(itertools.combinations(range(6),2))
    perms=[tuple(edges.index(tuple(sorted((p[a],p[b])))) for a,b in edges)
           for p in itertools.permutations(range(6))]
    return {normalize(row[i] for i in perm) for _,row in rows for perm in perms}


def build_table(allowed):
    size,prime=60013,536870909
    factors,adds=[1939,4411,8257],[1237,45599,17011]
    def keys(x):
        return [(x*a+b)%prime%size for a,b in zip(factors,adds)]
    slot=[-1]*size
    longest=0
    for x in sorted(allowed):
        previous={}
        queue=[]
        found=None
        def add(i, parent):
            nonlocal found
            if i in previous:
                return
            previous[i]=parent
            queue.append(i)
            if slot[i]<0:
                found=i
        for i in keys(x):
            add(i,None)
            if found is not None:
                break
        k=0
        while found is None and k<len(queue):
            parent=queue[k]
            k+=1
            for i in keys(slot[parent]):
                add(i,parent)
                if found is not None:
                    break
        if found is None:
            raise ValueError("uninsertable word")
        at,steps=found,0
        while previous[at] is not None:
            before=previous[at]
            slot[at]=slot[before]
            at=before
            steps+=1
        longest=max(longest,steps)
        slot[at]=x
    assert all(any(slot[k]==x for k in keys(x)) for x in allowed)
    assert sum(x>=0 for x in slot)==len(allowed)
    return {"size":size,"prime":prime,"factors":factors,"adds":adds,"slot":[x+1 for x in slot],"longest":longest}


def arr(values):
    return "#["+",".join(map(str,values))+"]"


def write(out, module, lines):
    (out/(module+".lean")).write_text("\n".join(lines)+"\n", encoding="utf-8")


def main():
    src,out=map(Path,sys.argv[1:3])
    raw=src.read_bytes()
    assert hashlib.sha256(raw).hexdigest()=="896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e"
    roots=[]
    for line in raw.decode().splitlines():
        i,flag,n,w=line.split()
        if flag=="K" and n=="6":
            roots.append((int(i),tuple(map(int,w))))
    assert [i for i,_ in roots]==list(range(5359,5470))
    allowed=words(roots)
    assert len(allowed)==47306
    t=build_table(allowed)
    witness=(json.dumps(t,separators=(",",":"))+"\n").encode()
    assert hashlib.sha256(witness).hexdigest()=="c6212ac4e66490e61a15f5db236971b20d2aff7ab3f231934a00e378af179636"
    out.mkdir(exist_ok=True,parents=True)
    (out/"six-orbit-table.json").write_bytes(witness)
    namespace="Erdos132.DenseProjection.AllSix"
    groups=[]
    tab=t["slot"]
    for gi,off in enumerate(range(0,len(tab),4096)):
        prefix="DenseTable"+str(gi)
        lines=["module","prelude","public import Init.Data.Array.Lemmas","public section","namespace "+namespace]
        sub=[]
        for pi,j in enumerate(range(off,min(off+4096,len(tab)),256)):
            tag=f"values{gi}P{pi}"
            lines.append(f"@[expose] def {tag} : Array Nat := "+arr(tab[j:j+256]))
            sub.append(tag)
        tag="group"+str(gi)
        groups.append(tag)
        lines+=["@[expose] def "+tag+" : Array (Array Nat) := "+arr(sub),"end "+namespace]
        write(out,prefix,lines)
    lines=["module","prelude","public import DenseOrbit"]+["public import DenseTable"+str(i) for i in range(len(groups))]
    lines+=["public section","namespace "+namespace,
            "@[expose] def groups : Array (Array (Array Nat)) := "+arr(groups),
            "@[expose] def stored (n : Nat) : Nat := groups[n/4096]![n%4096/256]![n%256]!",
            "@[expose] def recognizes (x : Nat) : Bool :="]
    for i,(a,b) in enumerate(zip(t["factors"],t["adds"])):
        lines.append(f"  (stored (((x*{a}+{b})%{t['prime']})%{t['size']}) == x+1)"+(" ||" if i<2 else ""))
    lines+=["@[expose] noncomputable def checkRoot (code : Nat) : Bool :=",
            "  (charts 6 (List.range 6)).all fun p => recognizes (encoded (chartWord code p))",
            "theorem recognizes_every_labelling (code : Nat) (checked : checkRoot code=true)",
            "    (p : List Nat) (len : p.length=6) (unique : p.Nodup)",
            "    (avail : ∀ a ∈ p, a ∈ List.range 6) : recognizes (encoded (chartWord code p))=true :=",
            "  oracle_of_all _ (List.range 6) p 6 len unique avail checked",
            "@[expose] def roots : Array Nat := "+arr(sum(c*4**e for e,c in enumerate(w)) for _,w in roots),
            "end "+namespace,"#print axioms "+namespace+".recognizes_every_labelling"]
    write(out,"DenseAllSix",lines)
    for i,_ in roots:
        q=i-5359
        lines=["module","prelude","public import DenseAllSix","public section","namespace "+namespace,
               "set_option maxRecDepth 1000000","set_option maxHeartbeats 0",
               f"theorem root{i} : checkRoot roots[{q}]! = true := by decide +kernel",
               "end "+namespace,f"#print axioms {namespace}.root{i}"]
        write(out,"DenseRoot"+str(i),lines)
    lines=["module","prelude"]+["public import DenseRoot"+str(i) for i,_ in roots]+[
        "public section","namespace "+namespace,"set_option maxRecDepth 100000","set_option maxHeartbeats 0",
        "private theorem cases111 (i : Fin 111) : "+" ∨ ".join(f"i={i}" for i in range(111))+" := by decide +kernel",
        "theorem all_roots (i : Fin 111) : checkRoot roots[i.val]! = true := by",
        "  rcases cases111 i with "+"|".join("rfl" for _ in range(111))]
    lines += [f"  · exact root{i}" for i,_ in roots]
    lines += ["end "+namespace,"#print axioms "+namespace+".all_roots"]
    write(out,"DenseAllSixVerified",lines)


if __name__=="__main__":
    main()
