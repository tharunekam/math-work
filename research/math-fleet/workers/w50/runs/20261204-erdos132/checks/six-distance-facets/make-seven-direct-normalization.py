"""Render every seven-site normalization record and the positive permutation theorem for each root."""
from pathlib import Path
import json,sys
packet,work=map(Path,sys.argv[1:])
work.mkdir(parents=True,exist_ok=True)
def read(p):return (packet/p).read_text(encoding="utf8")
def pack(w):return sum(int(c)<<(3*i) for i,c in enumerate(w))
def arr(xs):return "["+",".join(xs)+"]"
def emit(mod,deps,body,names):
    head="".join("import "+m+"\n" for m in sorted(set(deps)))
    head+="\nset_option maxHeartbeats 0\nset_option maxRecDepth 400000\nnamespace Erdos132.SevenNormalization\nopen Erdos132.DirectSixNormalization (Catalogue Page Shape layout)\n"
    end="\nend Erdos132.SevenNormalization\n"+"".join("#print axioms Erdos132.SevenNormalization."+n+"\n" for n in names)
    (work/(mod+".lean")).write_text(head+"\n".join(body)+end,encoding="utf8",newline="\n")
allwords=read("seven-star-direct/sources.txt").splitlines()
lower=[line.split(":")[0] for line in read("four-hue-seven.gram").splitlines() if line and not line.startswith("#")]
exception="000112013312233201123"
assert allwords[11151]==exception and set(lower).difference(allwords[:11151])=={exception}
lowerSet=set(lower)
negative=sorted(i for i,w in enumerate(allwords[:11151]) if w in lowerSet)
assert len(negative)==5069
dense={s:i for i,s in enumerate(negative)}
dense[11151]=5069
positive=[z["word"] for z in json.loads(read("seven-anchor-word-banks.json"))["seven"]]
oldWords=[z["base"] for z in json.loads(read("six-pin-banks.json"))]
assert len(positive)==36 and len(oldWords)==111
# LowerCore's 5,069 dense IDs are in ascending source order in both graders.
extraSlot=lower.index(exception);exmodule=f"SevenExtraDenyLower{extraSlot//32:03}"
spec="SevenDirectWordIndex"
emit(spec,["DirectSignedShapeIndex"],[
    "def wordTable : Array Nat := #"+arr(map(lambda w:str(pack(w)),positive)),
    "def word7 (i : Nat) : Nat := wordTable[i]?.getD 0",
    f"def signedShape (i : Nat) : Shape := if i=5069 then ⟨7,4,{pack(exception)}⟩ else Erdos132.DirectSixNormalization.negShape i",
    "def cat7 : Catalogue := ⟨36,word7,5070,signedShape⟩"],[])
emit("SevenDirectPhysicalNeg",[spec,"DirectPhysicalAllNeg",exmodule],[
    "theorem negatives (i : Nat) (small : i<5070) : Erdos132.SixPinExcluded.Denied (signedShape i).n (signedShape i).k (signedShape i).word := by\n"
    "  by_cases last : i=5069\n  · subst i\n    exact Erdos132.SixPinExcluded.deny11151\n"
    "  · simpa only [signedShape,if_neg last] using Erdos132.DirectSixNormalization.every_negative i (by omega)"],["negatives"])
records={};counts=[0]*5;total=0
for f in sorted((packet/"seven-root-direct").glob("*.pack")):
    for line in f.read_text(encoding="utf8").splitlines():
        if line.startswith("#"):r=int(line[1:]);records[r]=[]
        else:
            z,ps,hues=(int(v,36) for v in line.split("/"))
            assert 0<=ps<2**28 and 0<=hues<2**16
            if z>=0:
                word=positive[z];k=1+max(map(int,word));active=[(hues>>(4*j))%16 for j in range(k)]
                assert len(set(active))==k and max(active)<4
                full=active+[a for a in range(4) if a not in active]
                hues=sum(c<<(4*i) for i,c in enumerate(full));dest=z;bad=0;counts[0]+=1
            else:
                src=-1-z;dest=dense[src];bad=1
                order=next(n for n in (4,5,6,7) if n*(n-1)//2==len(allwords[src]));counts[order-3]+=1
            records[r].append(bad+2*dest+32768*ps+8796093022208*hues);total+=1
assert total==454656 and counts==[266,4717,394201,55468,4]
roots=[];pages_total=0
for root,w in enumerate(oldWords):
    rows=records[root];assert len(rows)==4096
    stem=f"SevenNormR{root:03}";old=pack(w)
    pages=[];facts=[];files=[]
    for start in range(0,4096,256):
        ix=start//256
        name=stem+f"Page{ix:02}";g=f"p{root}_{ix}";fact=f"valid{root}_{ix}"
        emit(name,["SevenNormalization",spec],[f"def {g} : Page := ⟨{start},#"+arr(map(str,rows[start:start+256]))+"⟩",
            f"theorem {fact} : checked {g} cat7 {old}=true := by decide"],[fact])
        files.append(name);pages.append(g);facts.append(fact);pages_total+=1
    combined=stem+"Layout";good=f"good{root}";cover=f"cover{root}";ls=f"pages{root}"
    emit(combined,files,[f"def {ls} : List Page := "+arr(pages),
        f"theorem {good} : {ls}.all (fun p=>checked p cat7 {old})=true := by\n  simp only [{ls},List.all_cons,List.all_nil,Bool.and_self,"+",".join(facts)+"]",
        f"theorem {cover} : layout 7 {ls}=true := by decide"],[good,cover])
    name=stem+"Physical";th=f"normal7_{root}"
    emit(name,[combined,"SevenDirectPhysicalNeg","SevenNormalizationPhysical"],[f"theorem {th} : Erdos132.DirectSixNormalization.Normal cat7 7 {old} :=\n  normal {good} {cover} negatives"],[th])
    roots.append((name,th))
emit("SevenNormAll",["DirectCatalogue6","SixPinExcluded"]+[m for m,_ in roots],[
    "theorem allRoots : Erdos132.SixPinExcluded.Every (fun i=>Erdos132.DirectSixNormalization.Normal cat7 7 (Erdos132.DirectSixNormalization.word6 i)) (List.range 111) :=\n  ⟨"+
        ",".join([th for _,th in roots]+["True.intro"])+"⟩",
    "theorem normal7 (i : Nat) (small : i<111) : Erdos132.DirectSixNormalization.Normal cat7 7 (Erdos132.DirectSixNormalization.word6 i) :=\n  "
    "Erdos132.SixPinExcluded.Every.member allRoots (List.mem_range.mpr small)"],["allRoots","normal7"])
print(json.dumps({"rows":total,"roots":len(roots),"pages":pages_total,"positive":counts[0],"signed":counts[1:]}))
