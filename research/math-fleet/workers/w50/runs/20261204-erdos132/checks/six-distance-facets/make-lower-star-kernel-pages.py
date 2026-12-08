"""Generate native finite coverage at orders four, five, and six."""
import itertools
import json
import sys
from pathlib import Path

source, output = map(Path, sys.argv[1:])
output.mkdir(parents=True,exist_ok=True)
keys=["4-4","4-5","5-4"]
headers=json.loads((source/"normalized-headers.json").read_text(encoding="utf8"))
four=json.loads((source/"four-site-orbits.json").read_text(encoding="utf8"))
def write(name,s):
    (output/(name+".lean")).write_text(s,encoding="utf8",newline="\n")
def array(xs):
    return "["+",".join(map(str,xs))+"]"
def packed(w):
    return sum(int(c) << (3*i) for i,c in enumerate(w))
def bst(xs, default):
    if len(xs)==1:
        key,val=xs[0]
        return f"(if x={key} then {val} else {default})"
    half=len(xs)//2
    return f"(if x<{xs[half][0]} then\n{bst(xs[:half],default)} else\n{bst(xs[half:],default)})"
def countTable(rows):
    return len(rows)
def targets(name, words):
    chunks=[words[i:i+64] for i in range(0,len(words),64)]
    s=""
    for j,chunk in enumerate(chunks):
        vals=[f"({1+max(map(int,w))},{packed(w)})" for w in chunk]
        s+=f"def {name}Chunk{j} : Array (Nat × Nat) := #"+array(vals)+"\n"
    s+=f"def {name}Chunks : Array (Array (Nat × Nat)) := #"+array(f"{name}Chunk{j}" for j in range(len(chunks)))+"\n"
    s+=f"def {name} (i : Nat) := (({name}Chunks[i/64]?).getD #[])[i%64]?.getD (0,0)\n"
    return s
def pre(imports):
    return "\n".join("import "+name for name in imports)+"\n\nnamespace Erdos132.LowerRootMasks\nopen Erdos132.SixRootMasks (Root)\nset_option maxRecDepth 150000\nset_option maxHeartbeats 0\n"
def end(*thms):
    return "\nend Erdos132.LowerRootMasks\n"+"".join("#print axioms Erdos132.LowerRootMasks."+t+"\n" for t in thms)

stages={}
overall=[]
for key in keys:
    label=key.replace("-","")
    meta=json.loads((source/("stage-"+key+".json")).read_text(encoding="utf8"))
    n,k=meta["old_order"],meta["palette"]
    hist=[[] for _ in meta["roots"]]
    for row in (source/("stage-"+key+".lifts")).read_text(encoding="utf8").splitlines():
        root,star,target,sites,colors=row.split()
        hist[int(root)].append(f"⟨{star},{target},{int(sites,36)},{int(colors,36)}⟩")
    assert sum(map(len,hist))==sum(meta["histogram"])
    name="LowerStage"+label
    st=pre(["FourSiteRoots"])
    st+=f"\ndef maxMask{label} : Nat := 2^({k}^{n-1})-1\n"
    st+=f"def header{label} (x : Nat) : Nat := "+bst([(h,"0x"+m) for h,m in headers[key]["heads"]],f"maxMask{label}")+"\n"
    st+=f"def orders{label} : List (List Nat) := ["+",\n".join(array(p) for p in itertools.permutations(range(n)))+"]\n"
    st+=targets("target"+label,meta["targets"])
    st+=f"def stage{label} : Stage := ⟨{n},{k},{len(meta['targets'])},header{label},target{label},orders{label}⟩\n"
    st+=f"theorem bounds{label} : projectionBounds stage{label}=true := by decide\n"
    st+=end("bounds"+label)
    write(name+"Table",st)
    parts=[]
    for i,r in enumerate(meta["roots"]):
        p=name+f"Root{i:03}";parts.append(p);row=f"root{label}_{i:03}"
        s=pre([name+"Table"])
        s+=f"def {row} : Root := ⟨{packed(r['base'])},{array('0x'+m for m in r['masks'])},{array(hist[i])}⟩\n"
        thms=[]
        for suffix,term in [("Orbit","orbit"),("Cover","cover"),("Mask","agrees"),("Lift","lifts")]:
            t=f"{row}{suffix}";thms.append(t)
            s+=f"theorem {t} : {term} stage{label} {row}=true := by decide\n"
        s+=end(*thms);write(p,s)
    join=pre(parts)
    ids=range(len(parts))
    join+=f"def bank{label} := "+array(f"root{label}_{i:03}" for i in ids)+"\n"
    thms=[]
    for suffix,term in [("Orbit","orbit"),("Cover","cover"),("Mask","agrees"),("Lift","lifts")]:
        target=f"stage{label}{suffix}";thms.append(target)
        join+=f"theorem {target} : bank{label}.all ({term} stage{label})=true := by\n"
        join+=f"  simp [bank{label},"+",".join(f"root{label}_{i:03}{suffix}" for i in ids)+"]\n"
    join+=f'''
theorem resolved{label} (r : Root) (hr : r∈bank{label}) {{star : Nat}} (bound : star<{k}^{n})
    (erasures : ∀ i<{n},∃ b∈bank{label},∃ p∈orders{label},
      subWord stage{label} r.word i (projection {k} star i)=permWord stage{label} b.word p) :
    ∃ t∈r.lifts,t.star=star ∧ t.target<{len(meta["targets"])} ∧
      Erdos132.PackedSubword.accepts {n+1} {k} {n+1} (target{label} t.target).1
        (extended stage{label} r.word star) (target{label} t.target).2 t.sites t.colors=true :=
  from_erasures stage{label} bank{label} bounds{label} stage{label}Orbit r
    (List.all_eq_true.mp stage{label}Mask r hr) (List.all_eq_true.mp stage{label}Cover r hr)
    (List.all_eq_true.mp stage{label}Lift r hr) bound erasures
'''
    join+=end("resolved"+label)
    write(name+"All",join)
    stages[name]={"table":name+"Table","pages":parts,"join":name+"All"}
    overall.append(name+"All")

for k,info in four.items():
    k=int(k); name=f"FourRaw{k}"
    words=info["targets"];s=pre(["FourSiteRoots"]);s+=targets("fourTarget"+str(k),words)
    s+=f"def fourStage{k} : Stage := ⟨3,{k},{len(words)},fun _=>0,fourTarget{k},[]⟩\n"+end()
    write(name+"Table",s);parts=[];pages=[]
    for i in range(0,len(info["records"]),256):
        page=i//256;row=f"four{k}_{page:03}";part=name+f"Page{page:03}";parts.append(part);pages.append(row)
        s=pre([name+"Table"])
        s+=f"def {row} : FourPage := ⟨{i},{array(int(v,36) for v in info['records'][i:i+256])}⟩\n"
        s+=f"theorem {row}ok : {row}.valid fourStage{k}=true := by decide\n"+end(row+"ok")
        write(part,s)
    st=pre(parts);st+=f"def fourPages{k} := "+array(pages)+"\n"
    st+=f"theorem fourPages{k}Valid : fourPages{k}.all (fun p => p.valid fourStage{k})=true := by\n"
    st+="  simp [fourPages"+str(k)+","+",".join(p+"ok" for p in pages)+"]\n"
    st+=f"theorem fourPages{k}Cover : (List.range ({k}^6)).all (fun t => fourPages{k}.any (fun p => p.includes t))=true := by decide\n"
    st+=f"theorem allFour{k} {{w : Nat}} (h : w<{k}^6) : ∃ c,fourValid fourStage{k} w c=true :=\n  four_exhaustive fourStage{k} fourPages{k} fourPages{k}Valid fourPages{k}Cover h\n"+end("allFour"+str(k))
    write(name+"All",st)
    stages[name]={"table":name+"Table","pages":parts,"join":name+"All"};overall.append(name+"All")

(output/"plan.json").write_text(json.dumps(stages),encoding="utf8")
print(json.dumps({k:len(v["pages"]) for k,v in stages.items()}))
