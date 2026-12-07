"""Turn all small algebraic and two-circle witnesses into closed Lean checks."""
import hashlib
import itertools
import json
from pathlib import Path
import sys

src=Path(__file__).resolve().parent
catalogue,output=map(Path,sys.argv[1:3]);output.mkdir(exist_ok=True,parents=True)
def read(path,sha):
    s=path.read_bytes();assert hashlib.sha256(s).hexdigest()==sha
    return s.decode()
data=json.loads(read(src/"data.json","310ad5b0532f39e570eec8fc8d996662fa3298647dd01e289cb9deb51af34e8c"))
raw=read(catalogue,"896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e")
models={int(i):w for i,flag,n,w in map(str.split,raw.splitlines())}
def pack(word,base):
    return sum(int(c)*base**i for i,c in enumerate(word))
def position(n,a,b):
    if a>b: a,b=b,a
    return a*(2*n-1-a)//2+b-a-1
def joint(r):
    root,rare,x,y,last,witness=r
    seen={}
    base=[3 if c==rare else seen.setdefault(c,len(seen)) for c in map(int,models[root])]
    spoke=lambda u,i:(u//5**i)%5
    word=[base[position(6,i,j)] if j<6 else spoke(x if j==6 else y,i) if i<6 else last
          for i,j in itertools.combinations(range(8),2)]
    return "".join(map(str,word)),witness
def encode(old,word,w):
    assert len(word)==old*(old+1)//2
    if isinstance(w,dict):
        assert w["kind"]=="circles"
        srcid=5525
        sites=w["centres"]+w["sites"]
        hues=[]
    else:
        srcid,sites,hues=w
    return [old,pack(word,5),srcid,pack(sites,16),pack(hues,8)]
entries=[]
for key,old in [("high_obstructions",7),("final_words",8),("double_obstructions",6)]:
    for rec in data[key]:
        word,w=rec[-2:]
        entries.append(encode(old,word,w))
for row in data["double_pair_cover"]:
    word,w=joint(row)
    entries.append(encode(7,word,w))
assert len(entries)==1601
def dump(name,lines):
    (output/(name+".lean")).write_text("\n".join(lines)+"\n",encoding="utf-8")
ns="Erdos132.FiveColourRejection"
parts=[]
for g,lo in enumerate(range(0,len(entries),32)):
    name="FiveRejectionPage"+str(g)
    chunk=entries[lo:lo+32]
    lines=["module","public import FiveColourRejection","public section","namespace "+ns,
           "set_option maxHeartbeats 0","set_option maxRecDepth 100000",
           "@[expose] def cases"+str(g)+" : List Entry := ["+
           ",".join("⟨"+",".join(map(str,row))+"⟩" for row in chunk)+"]",
           f"theorem checked{g} : cases{g}.all test=true := by decide +kernel",
           "end "+ns,f"#print axioms {ns}.checked{g}"]
    dump(name,lines);parts.append(name)
lines=["module",*["public import "+p for p in parts],"public section","namespace "+ns,
       "set_option maxHeartbeats 0","set_option maxRecDepth 100000",
       "@[expose] def corpus : List Entry := "+" ++ ".join("cases"+str(i) for i in range(len(parts))),
       "theorem size : corpus.length=1601 := by decide +kernel",
       "theorem all_checked (e : Entry) (mem : e∈corpus) : test e=true := by",
       "  simp only [corpus,List.mem_append] at mem",
       "  rcases mem with "+"|".join("h" for _ in parts),
       *[f"  · exact List.all_eq_true.mp checked{i} e h" for i in range(len(parts))],
       "end "+ns,"#print axioms "+ns+".size","#print axioms "+ns+".all_checked"]
dump("FiveRejectionBank",lines)
dump("FiveRejectionPhysicalBank",["import FiveRejectionBank","import FiveRejectionGeometry","namespace "+ns,
    "theorem all_impossible (e : Entry) (mem : e∈corpus) : ¬ Erdos132.PatternRestriction.Realizable (board (e.old+1) e.word) :=",
    "  impossible e (all_checked e mem)","end "+ns,"#print axioms "+ns+".all_impossible"])
(output/"rejection-order.json").write_text(json.dumps(parts+["FiveRejectionBank"])+"\n")
