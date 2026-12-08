"""Generate direct positive/permutation and signed-rejection sheets at orders 4–6."""
from collections import defaultdict
from pathlib import Path
import json,sys
packet,work=map(Path,sys.argv[1:])
work.mkdir(exist_ok=True,parents=True)
def read(p):return (packet/p).read_text(encoding="utf8")
def arr(a):return "["+",".join(a)+"]"
def pack(w):return sum(int(x)<<(3*i) for i,x in enumerate(w))
def tup(items):return "⟨"+", ".join([*items,"True.intro"])+"⟩" if items else "True.intro"
def tree(seq,op):
    if len(seq)==1:return seq[0]
    mid=len(seq)//2
    return op(tree(seq[:mid],op),tree(seq[mid:],op))
def emit(name,deps,body,audit):
    h="".join("import "+d+"\n" for d in sorted(set(deps)))
    h+="\nset_option maxHeartbeats 0\nset_option maxRecDepth 400000\nnamespace Erdos132.DirectSixNormalization\n"
    end="\nend Erdos132.DirectSixNormalization\n"+"".join("#print axioms Erdos132.DirectSixNormalization."+n+"\n" for n in audit)
    (work/(name+".lean")).write_text(h+"\n".join(body)+end,encoding="utf8",newline="\n")
sources=read("six-pin-pair-direct/sources.txt").splitlines()
low=[l.partition(":")[0] for l in read("four-hue-seven.gram").splitlines() if l and not l.startswith("#")]
lowpage={w:j//32 for j,w in enumerate(low)}
four=json.loads(read("lower-star-lifts/four-site-orbits.json"))["4"]
first=json.loads(read("lower-star-lifts/stage-4-4.json"))
second=json.loads(read("lower-star-lifts/stage-5-4.json"))
positive={4:four["targets"][:-1],5:first["targets"][:first["positive_targets"]],6:second["targets"][:second["positive_targets"]]}
assert tuple(map(len,positive.values()))==(21,269,111)
assert positive[4]==[z["base"] for z in first["roots"]] and positive[5]==[z["base"] for z in second["roots"]]
assert positive[6]==[z["base"] for z in json.loads(read("six-pin-banks.json"))]
rows={};signed=set()
for path in sorted((packet/"lower-direct").glob("*.pack")):
    n=int(path.name.split("-")[1])
    for line in path.read_text().splitlines():
        if line.startswith("#"): root=int(line[1:]);rows[n,root]=[]
        else:
            z,s,c=(int(k,36) for k in line.split("/"));rows[n,root].append((z,s,c))
            if z<0:signed.add(-1-z)
neg=sorted(signed);dense={s:i for i,s in enumerate(neg)}
assert len(neg)==5069 and all(sources[i] in lowpage for i in neg)
arity={t*(t-1)//2:t for t in range(4,7)}
pages=[];pnames=[];signedchecks=[];inputs=[]
for start in range(0,len(neg),64):
    page=start//64;name=f"DirectWordLeaf{page:03}";ns=f"negative{page:03}";subs=neg[start:start+64]
    cells=[]
    for i in subs:
        w=sources[i];cells.append(f"⟨{arity[len(w)]},{1+max(map(int,w))},{pack(w)}⟩")
    emit(name,["DirectSixNormalization"],[f"def {ns} : Array Shape := #"+arr(cells)],[])
    pages.append(name);pnames.append(ns)
leafTable="DirectSignedShapeIndex"
emit(leafTable,pages,["def negativeChunks : Array (Array Shape) := #"+arr(pnames),
    "def negShape (i : Nat) : Shape := (((negativeChunks[i/64]?).getD #[])[i%64]?).getD ⟨0,0,0⟩"],[])
for start in range(0,len(neg),64):
    p=start//64;name=f"DirectPhysicalNeg{p:03}";ids=neg[start:start+64]
    term=f"((List.range {len(ids)}).map (fun j=>j+{start}))"
    fact=f"excluded{p:03}";inputs.append(term)
    body=[f"theorem {fact} : Erdos132.SixPinExcluded.Every (fun i=>Erdos132.SixPinExcluded.Denied (negShape i).n (negShape i).k (negShape i).word) {term} :=\n  "+tup(["Erdos132.SixPinExcluded.deny"+str(i) for i in ids])]
    deps=[f"SixPinDeniedLower{lowpage[sources[i]]:03}" for i in ids]
    emit(name,[leafTable,"SixPinExcluded"]+deps,body,[fact]);signedchecks.append((name,fact))
merged=tree(inputs,lambda x,y:f"({x} ++ {y})")
mergedProof=tree([q for _,q in signedchecks],lambda x,y:f"(Erdos132.SixPinExcluded.Every.append {x} {y})")
emit("DirectPhysicalAllNeg",[leafTable,"SixPinExcluded"]+[m for m,_ in signedchecks],[
    "theorem partitionNeg : List.range 5069="+merged+" := by decide",
    "theorem every_negative (i : Nat) (hi : i<5069) : Erdos132.SixPinExcluded.Denied (negShape i).n (negShape i).k (negShape i).word := by\n"
    "  have mem : i∈List.range 5069 := List.mem_range.mpr hi\n  rw [partitionNeg] at mem\n"
    "  exact Erdos132.SixPinExcluded.Every.member "+mergedProof+" mem"],["partitionNeg","every_negative"])
root_summaries=defaultdict(list); numeric=[];pages_total=0;row_total=0
for n,words in positive.items():
    spec=f"DirectCatalogue{n}";value=f"word{n}";cat=f"cat{n}"
    emit(spec,[leafTable],[f"def words{n} : Array Nat := #"+arr(map(lambda w:str(pack(w)),words)),
         f"def {value} (i : Nat) : Nat := (words{n}[i]?).getD 0",
         f"def {cat} : Catalogue := ⟨{len(words)},{value},5069,negShape⟩"],[])
    oldWords=[""] if n==4 else positive[n-1]
    for root,old in enumerate(oldWords):
        records=rows[n,root];count=4096 if n==4 else 4**(n-1)
        assert len(records)==count
        stem=f"DirectStep{n}R{root:03}";decls=[];facts=[];deps=[]
        for start in range(0,count,128):
            page=start//128;name=stem+f"Page{page:02}";decl=f"page{n}_{root}_{page}";num=f"check{n}_{root}_{page}"
            values=[]
            for z,sites,hues in records[start:start+128]:
                if z>=0:
                    k=1+max(map(int,words[z]))
                    active=[(hues>>(4*j))%16 for j in range(k)]
                    assert len(set(active))==k and max(active)<4
                    colors=active+[c for c in range(4) if c not in active]
                    hues=sum(v<<(4*j) for j,v in enumerate(colors));tag=z;bad=0
                else:tag=dense[-1-z];bad=1
                assert 0<=tag<16384 and 0<=sites<2**24 and 0<=hues<2**16
                values.append(str(bad+2*tag+32768*sites+549755813888*hues))
            emit(name,[spec],[f"def {decl} : Page := ⟨{start},#"+arr(values)+"⟩",
                f"theorem {num} : {decl}.checked {cat} {n} {pack(old)}=true := by decide"],[num])
            decls.append(decl);facts.append(num);deps.append(name);pages_total+=1
        layout=stem+"Layout";ls=f"parts{n}_{root}";ok=f"checked{n}_{root}";cover=f"covers{n}_{root}"
        emit(layout,deps,[f"def {ls} : List Page := "+arr(decls),
            f"theorem {ok} : {ls}.all (fun p=>p.checked {cat} {n} {pack(old)})=true := by\n  simp only [{ls},List.all_cons,List.all_nil,Bool.and_self,"+",".join(facts)+"]",
            f"theorem {cover} : layout {n} {ls}=true := by decide"],[ok,cover]);numeric.append(layout)
        physical=stem+"Normal";q=f"normal{n}_{root}";target=f"Normal {cat} {n} {pack(old)}"
        emit(physical,[layout,"DirectPhysicalAllNeg","PhysicalSixNormalization"],[
            f"theorem {q} : {target} := by\n  intro raw bounded actual\n  exact normalize {ok} {cover} bounded every_negative actual"],[q])
        root_summaries[n].append((physical,q));row_total+=count
assert row_total==284928 and len(numeric)==291
for n,rps in root_summaries.items():
    if n==4:continue
    nm=f"DirectNormalization{n}";proof=tup([q for _,q in rps])
    term=f"(List.range {len(rps)})";cond=f"Normal cat{n} {n} (word{n-1} id)"
    emit(nm,[f"DirectCatalogue{n-1}","SixPinExcluded"]+[m for m,_ in rps],[
        f"theorem every{n} : Erdos132.SixPinExcluded.Every (fun id=>{cond}) {term} :=\n  "+proof,
        f"theorem normalized{n} (id : Nat) (small : id<{len(rps)}) : {cond} :=\n  Erdos132.SixPinExcluded.Every.member every{n} (List.mem_range.mpr small)"],[f"every{n}",f"normalized{n}"])
print(json.dumps({"rows":row_total,"signed_sources":len(neg),"numeric_pages":pages_total,"step_roots":len(numeric)}))
