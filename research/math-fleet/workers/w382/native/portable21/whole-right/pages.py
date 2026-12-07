"""Decode hashed physical certificates and emit bounded stock-kernel proof modules."""
import base64
from hashlib import sha256
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
NS = "Erdos142Interval90.WholeRight"


def roots(source):
    meta = json.loads((source/"manifest.json").read_bytes())
    raw_index = (source/"index.json").read_bytes()
    assert sha256(raw_index).hexdigest() == meta["index_sha256"]
    index = json.loads(raw_index)
    chunks = []
    for p in meta["pages"]:
        data = base64.b64decode((source/p["file"]).read_bytes().strip(),validate=True)
        assert len(data) == p["bytes"] and sha256(data).hexdigest() == p["sha256"]
        chunks.append(data)
    data = b"".join(chunks)
    assert sha256(data).hexdigest() == meta["binary_sha256"]
    parts = index["partitions"]
    assert all(sum(p)==45 and all(0<w<=20 for w in p) for p in parts)
    words = index["lefts"]
    assert words==sorted(set(words)) and len(words)==meta["replay"]["roots"]
    offset = nodes = 0
    def read():
        nonlocal offset,nodes
        b=data[offset]
        offset+=1
        nodes+=1
        if b<45:
            a,x=read()
            c,y=read()
            return (b+45,a,c),1+x+y
        i=b-45
        if b==255:
            assert offset+2<=len(data)
            i=int.from_bytes(data[offset:offset+2],"little")
            offset+=2
            assert i>=210
        return parts[i],1
    for word,length in zip(words,index["lengths"],strict=True):
        before=offset
        t,n=read()
        assert offset-before==length
        yield word,t,n
    assert offset==len(data) and nodes==meta["replay"]["nodes"]


def generate(build,source,prefix,budget=768):
    """Ground decisions are bounded by budget even for a root with 28,741 nodes."""
    pages,imports,decls,results=[],set(),[],[]
    weight=0
    serial=0
    def module():
        return f"{prefix}Page{len(pages):04}"
    def save(name,lines):
        (build/(name+".lean")).write_text("\n".join(lines)+"\n",encoding="utf8",newline="\n")
    def flush():
        nonlocal weight
        if not decls:
            return
        name=module()
        save(name,["import WholeRight",*("import "+m for m in sorted(imports)),"","namespace "+NS,
                   "open Erdos142Interval90.PhysicalDecision",
                   "open Erdos142Interval90.PhysicalMaskedDecision (check split_checked)",
                   "set_option maxHeartbeats 0","set_option maxRecDepth 131072",*decls,"end "+NS])
        pages.append(name)
        decls.clear()
        imports.clear()
        weight=0
    def size(t):
        return 1 if isinstance(t,list) else 1+size(t[1])+size(t[2])
    def render(t):
        if isinstance(t,list):
            return "(.leaf ["+",".join(map(str,t))+"])"
        return f"(.split {t[0]} {render(t[1])} {render(t[2])})"
    def emit(t,on,off,n):
        nonlocal serial,weight
        name=f"{prefix[0].lower()+prefix[1:]}Tree{serial:06}"
        serial+=1
        deps=[]
        if n<=budget:
            term,proof,charge=render(t),"(by decide +kernel)",n
        else:
            j,a,b=t
            nl=size(a)
            left,ml=emit(a,on,off|(1<<j),nl)
            right,mr=emit(b,on|(1<<j),off,n-1-nl)
            deps=[ml,mr]
            term=f"(.split {j} {left} {right})"
            proof=f"split_checked (by decide) {left}_ok {right}_ok"
            charge=1
        if weight and weight+charge>budget:
            flush()
        imports.update(m for m in deps if m!=module())
        decls.extend([f"def {name} : Certificate := {term}",
                      f"theorem {name}_ok : check 19 {on} {off} {name} = true := {proof}"])
        weight+=charge
        return name,module()

    root_page={}
    for word,t,n in roots(source):
        name,m=emit(t,word,0,n)
        root_page[name]=m
        results.append((word,name))
    flush()
    root_modules=[]
    groups=[]
    for block in range(0,len(results),48):
        group=results[block:block+48]
        mod=f"{prefix}Bank{block//48:03}"
        name=mod[0].lower()+mod[1:]
        table="["+",".join(str(w) for w,_ in group)+"]"
        proof="empty_bank"
        for _,certificate in reversed(group):
            proof=f"(cons_bank (safe_of_check {certificate}_ok) {proof})"
        # Gather imports for the roots in this group, allowing one certificate to span pages.
        needed={root_page[certificate] for _,certificate in group}
        save(mod,[*("import "+v for v in sorted(needed)),"","namespace "+NS,
                  "set_option maxRecDepth 131072","set_option maxHeartbeats 0",f"def {name} : List Nat := {table}",
                  f"theorem {name}_safe : Bank {name} := {proof}","end "+NS])
        groups.append((name,name+"_safe"))
        root_modules.append(mod)
    while len(groups)>1:
        next_layer=[]
        for i in range(0,len(groups),2):
            if i+1==len(groups):next_layer.append(groups[i])
            else:
                a,ha=groups[i]
                b,hb=groups[i+1]
                next_layer.append((f"({a}++{b})",f"(append_banks {ha} {hb})"))
        groups=next_layer
    table,proof=groups[0]
    mod=prefix+"Results"
    name=prefix[0].lower()+prefix[1:]+"Cases"
    save(mod,[*("import "+v for v in root_modules),"","namespace "+NS,f"def {name} : List Nat := {table}",
              f"theorem {name}_safe : Bank {name} := {proof}","#print axioms "+name+"_safe","end "+NS])
    return pages+root_modules+[mod]
