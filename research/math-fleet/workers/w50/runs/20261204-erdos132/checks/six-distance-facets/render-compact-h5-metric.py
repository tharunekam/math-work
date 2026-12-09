"""Generate exact subword embeddings, orbit witnesses and signed metric identities."""
from pathlib import Path
import json,sys
packet=Path(__file__).resolve().parent;out=Path(sys.argv[1]);out.mkdir(exist_ok=True,parents=True)
graphs=json.loads((packet/"compact-nine-observer-graphs.json").read_text())
cases=json.loads((packet/"compact-h5-eleven-twelve.json").read_text())
blocked=json.loads((packet/"compact-nine-sided-triples.json").read_text())["rows"]
def pack(xs,base):
    n=0
    for x in reversed(xs):n=base*n+int(x)
    return n
def word(r,stars):
    b=graphs[r];n=7+len(stars);edges={(a,v):c for a,v,c in b["pairs"]}
    def label(i,j):
        if j<7:return b["base"][i*(13-i)//2+j-i-1]
        if i<7:return stars[j-7]//5**i%5
        return edges[stars[i-7],stars[j-7]]
    return "".join(str(label(i,j)) for i in range(n) for j in range(i+1,n))
def page(name,body):
    (out/(name+".lean")).write_text("\n".join(["import PackedSubword","set_option maxRecDepth 100000","set_option maxHeartbeats 0","namespace Erdos132.CompactMetric","open Erdos132.PackedSubword","open Erdos132.ReflectedPattern","open Erdos132.ReflectedSparse",*body,"end Erdos132.CompactMetric",""]),encoding="utf8", newline="\n")
schedule=[]
def batch(name,entries,width=8):
    for j in range(0,len(entries),width):
        nm=f"{name}{j:03}";page(nm,entries[j:j+width]);schedule.append(nm)
tr=[]
for i,e in enumerate(blocked):
    assert int(e["full"])==pack(word(e["r"],e["ss"]),8)
    k=1+max(map(int,e["small"]));th=f"blocked{i}"
    tr.append(f"theorem {th} : accepts 10 5 6 {k} {e['full']} {e['fromWord']} {pack(e['vertices'],16)} {pack(e['hues'],16)}=true := by decide\n#print axioms {th}")
batch("CompactTripleInclusions",tr)
orbits=[]
for n,key in [(11,"eleven_isomorphisms"),(12,"twelve_isomorphisms")]:
    for i,e in enumerate(cases[key]):
        outer=cases["twelve_word"] if n==12 else next(w["word"] for w in cases["eleven_deletion_representatives"] if w["del"]==e["omit"])
        inner=word(e["r"],e["ss"]);th=f"orbit{n}_{i}"
        orbits.append(f"theorem {th} : accepts {n} 5 {n} 5 {pack(outer,8)} {pack(inner,8)} {pack(e['sites'],16)} {pack(e['hues'],16)}=true := by decide\n#print axioms {th}")
batch("CompactOrbitInclusions",orbits,4)
ratio=[(12,cases["twelve_word"],cases["twelve_metric_identities"])]+[(11,w["word"],w["identities"]) for w in cases["eleven_deletion_representatives"]]
vals=cases["squared_distances_in_word_order"]
for idx,(n,w,rows) in enumerate(ratio):
    nm=f"CompactExactMetric{idx}";body=[]
    for d in rows:
        j=d["v"];m=vals[j];scale=d["scale"];assert d["a"]==[0,0] and d["b"]==[2,0]
        body+=[f"def terms{idx}_{j} : List WeightedMinor := ["+",".join(f"({p},[(1,{z})])" for p,z in d["terms"])+"]",
            f"theorem ratio{idx}_{j} : isZero (sub (mul (constant {scale}) (mul (indeterminate 2) (mul (indeterminate 5) (sub (indeterminate (primeKey {j})) (mul (constant {m}) (indeterminate 2)))))) (sumTerms (table {n} 5 {pack(w,8)}) terms{idx}_{j}))=true := by decide",
            f"#print axioms ratio{idx}_{j}"]
    page(nm,body);schedule.append(nm)
(out/"CompactMetricSchedule.txt").write_text("\n".join(schedule)+"\n")
print(json.dumps({"obstruction_maps":len(tr),"complete_word_isomorphisms":len(orbits),"metric_identities":sum(len(x[2]) for x in ratio),"modules":len(schedule)}))
