"""Emit 1397 distinct old-site extraction charts and all marked-root cutoffs."""
import hashlib
import itertools
import json
from pathlib import Path
import sys

source=Path(__file__).resolve().parent
cat,out=map(Path,sys.argv[1:3]);out.mkdir(parents=True,exist_ok=True)
def read(p,sha):
    raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==sha
    return raw.decode()
data=json.loads(read(source/"data.json","310ad5b0532f39e570eec8fc8d996662fa3298647dd01e289cb9deb51af34e8c"))
models={int(i):(int(n),w) for i,flag,n,w in map(str.split,read(cat,"896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e").splitlines())}
def pack(values,base):
    return sum(int(v)*base**j for j,v in enumerate(values))
def tagged(root,rare):
    n,w=models[root];ordinary={}
    digits=[3 if c==rare else ordinary.setdefault(c,len(ordinary)) for c in map(int,w)]
    palette=[ordinary.get(k,-1) for k in range(4)];palette[rare]=3
    for k in range(4):
        if palette[k]<0:palette[k]=next(z for z in range(4) if z not in palette)
    return n,digits,palette
def scan(g,double=False):
    for row in g:
        id=row["id"];mark=row["rare"];order,word,p=tagged(id,mark)
        for rawMask,aid,sites,colours,size,feasible in row["masks"]:
            mask=1<<rawMask if double else rawMask
            key=(order,id,mark,mask)
            back=[colours.index(k) for k in range(4)]
            witness=(order-1,pack(word,5),aid,pack(sites,16),pack(back,8),mask)
            if key in found:assert found[key]==witness
            found[key]=witness
found={}
scan(data["high_masks"]);scan(data["partners"]);scan(data["double_roots"],True)
assert len(found)==1397
records=[]
for k in sorted(found):
    old,board,aid,sites,hues,mask=found[k]
    records.append("⟨⟨"+",".join(map(str,[old,board,aid,sites,hues]))+"⟩,"+str(mask)+"⟩")
ns="Erdos132.RedMask"
def write(n,lines):
    (out/(n+".lean")).write_text("\n".join(lines)+"\n",encoding="utf-8")
pages=[]
for i,lo in enumerate(range(0,len(records),32)):
    name="RedMaskPage"+str(i);pages.append(name)
    write(name,["module","public import RedMask","public section","namespace "+ns,"set_option maxHeartbeats 0",
       "set_option maxRecDepth 100000",f"@[expose] def page{i} : List Chart := ["+",".join(records[lo:lo+32])+"]",
       f"theorem verified{i} : page{i}.all agrees=true := by decide +kernel",
       "end "+ns,f"#print axioms {ns}.verified{i}"])
write("RedMaskBank",["module",*["public import "+p for p in pages],"public section","namespace "+ns,
        "set_option maxRecDepth 100000","set_option maxHeartbeats 0",
        "@[expose] def charts : List Chart := "+" ++ ".join("page"+str(i) for i in range(len(pages))),
        "theorem count : charts.length=1397 := by decide +kernel",
        "theorem all_checked (s : Chart) (mem : s∈charts) : agrees s=true := by",
        "  simp only [charts,List.mem_append] at mem","  rcases mem with "+"|".join("h" for _ in pages),
        *[f"  · exact List.all_eq_true.mp verified{i} s h" for i in range(len(pages))],
        "end "+ns,"#print axioms "+ns+".count","#print axioms "+ns+".all_checked"])
high=data["high_masks"];double=data["double_roots"]
assert len(high)==66 and len(double)==34
def entry(q):
    n,w,h=tagged(q["id"],q["rare"])
    val=[n-1,pack(w,5),q["id"],pack(range(n),16),pack(h,8)]
    return "⟨"+",".join(map(str,val))+"⟩"
hs=["⟨"+entry(q)+","+str(q["rare"])+",⟨"+",".join(map(str,q["weight"]))+"⟩,"+str(q["level"])+"⟩" for q in high]
ds=["⟨"+entry(q)+","+str(q["rare"])+",⟨0,0,0⟩,0⟩" for q in double]
case=lambda q:"("+str(q["id"])+","+str(q["rare"])+")"
lines=["module","public import RedMask","public import NineSpokeWeight","public section","namespace Erdos132.MarkedFourRoots",
       "open Erdos132.Coverage Erdos132.Coverage.Catalogue Erdos132.FiveColourRejection Erdos132.NineSpokeWeight",
       "set_option maxHeartbeats 0","set_option maxRecDepth 100000","structure Root where",
       "  original : Entry","  mark : Fin 4","  weights : Counts","  cutoff : Nat",
       "@[expose] def high : List Root := ["+",".join(hs)+"]",
       "@[expose] def matching : List Root := ["+",".join(ds)+"]",
       "@[expose] def highIDs : List (Nat×Nat) := ["+",".join(map(case,high))+"]",
       "@[expose] def matchingIDs : List (Nat×Nat) := ["+",".join(map(case,double))+"]",
       "@[expose] def key (r : Root) := (r.original.source,r.mark.val)",
       "theorem high_keys : high.map key=highIDs := by decide +kernel",
       "theorem matching_keys : matching.map key=matchingIDs := by decide +kernel",
       "@[expose] def colours (n code base : Nat) : List Nat :=",
       "  (List.range n).flatMap fun i => ((List.range n).filter (fun j => decide (i<j))).map fun j => (code/base^(edgePos n i j))%base",
       "@[expose] def isolated (n code mark : Nat) : Bool :=",
       "  (List.range n).any fun i => (List.range n).all fun j => i==j || (code/4^(edgePos n (min i j) (max i j)))%4 != mark",
       "@[expose] def blue (r : Root) := (colours (r.original.old+1) r.original.word 5).count 3",
       "@[expose] def weightsOK (r : Root) : Bool :=",
       "  let h := colours (r.original.old+1) r.original.word 5",
       "  (r.cutoff == level r.weights ⟨h.count 0,h.count 1,h.count 2⟩) &&",
       "  (List.range 8).all (fun red => decide (red<4 ∨ 6<red+blue r ∨ (7-red)*largest r.weights<r.cutoff))",
       "@[expose] def chartOK (r : Root) : Bool :=",
       "  if h : r.original.source<5525 then decide (Four r.original ⟨r.original.source,h⟩ ∧",
       "    hue r.original r.mark=3 ∧ ∀ c : Fin 4,(hue r.original c).val<4) else false",
       "theorem high_charts : high.all chartOK=true := by decide +kernel",
       "theorem matching_charts : matching.all chartOK=true := by decide +kernel",
       "theorem high_cutoffs : high.all weightsOK=true := by decide +kernel",
       "@[expose] def idx7 (j : Fin 36) : Id := ⟨5471+j.val,by omega⟩",
       "@[expose] def idx6 (j : Fin 111) : Id := ⟨5359+j.val,by omega⟩",
       "theorem seven_eligible : ∀ j : Fin 36, ∀ c : Fin 4,",
       "    (colours 7 (codes (idx7 j)) 4).count c.val≤5 → isolated 7 (codes (idx7 j)) c.val=true →",
       "    ((idx7 j).val,c.val)∈highIDs ∨ ((idx7 j).val,c.val)=(5493,3) := by decide +kernel",
       "theorem six_eligible : ∀ j : Fin 111, ∀ c : Fin 4,",
       "    (colours 6 (codes (idx6 j)) 4).count c.val≤1 → ((idx6 j).val,c.val)∈matchingIDs := by decide +kernel"]
p=[1,0,4,5,2,3,6];h=[0,3,2,1];w=pack(p,16)*2**16+pack(h,4)*2**52
lines += [f"theorem symmetry : Valid 7 7 (by decide) (codes (5493 : Id)) (codes (5493 : Id)) {w} := by decide +kernel",
          f"theorem swaps_mark : Erdos132.Coverage.colour {w} (3:Fin 4)=1 := by decide +kernel",
          "theorem target_mark : (5493,1)∈highIDs := by decide +kernel","end Erdos132.MarkedFourRoots"]
lines += ["#print axioms Erdos132.MarkedFourRoots."+t for t in
          ["high_keys","matching_keys","high_charts","matching_charts","high_cutoffs","seven_eligible","six_eligible","symmetry","swaps_mark","target_mark"]]
write("MarkedFourRoots",lines)
(out/"mask-order.json").write_text(json.dumps(pages+["RedMaskBank","MarkedFourRoots"])+"\n")
