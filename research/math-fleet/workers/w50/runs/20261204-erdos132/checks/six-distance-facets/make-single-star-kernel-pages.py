"""Render the complete four-pin test and all certified eight-site terminal charts."""
from pathlib import Path
import itertools, json, sys
packet, output=map(Path,sys.argv[1:])
output.mkdir(parents=True,exist_ok=True)
read=lambda n:json.loads((packet/n).read_text(encoding="utf8"))
bank=read("seven-anchor-word-banks.json")
masks=read("single-star-four-pin-masks.json")["roots"]
order=read("single-star-orders.json")
head=read("single-star-five-headers.json")["headers"]
def arr(xs):return "["+",".join(map(str,xs))+"]"
def packed(w):return sum(int(v)<<(3*i) for i,v in enumerate(w))
def write(name,body):(output/(name+".lean")).write_text(body,encoding="utf8",newline="\n")
def start(names):
    return "\n".join("import "+n for n in names)+"\n\nnamespace Erdos132.SingleStarPrefix\nopen Erdos132.ReflectedPattern (Certificate)\nset_option maxRecDepth 200000\nset_option maxHeartbeats 0\n"
def end(*names):
    return "\nend Erdos132.SingleStarPrefix\n"+"".join("#print axioms Erdos132.SingleStarPrefix."+n+"\n" for n in names)
def grams(name):
    lines=(packet/name).read_text(encoding="utf8").splitlines()
    keys=json.loads(next(s[9:] for s in lines if s.startswith("# packed=")))
    rows=[]
    for line in lines:
        if not line or line[0]=="#":continue
        word,scale,factors,terms=line.split(":")
        if len(word)!=15:continue
        fs=[divmod(int(x,36),8) for x in factors.split(".")]
        ms=[]
        for t in terms.split(","):
            a=t.split("/");ms.append((keys[int(a[0],36)],int(a[2],36) if len(a)>2 else 1,int(a[1],36)))
        rows.append((word,int(scale,36),fs,ms))
    return rows
catalog=grams("four-hue-seven.gram")+grams("anchored-five-hue.gram")
assert len(catalog)==5312
witness={}
for line in (packet/"single-star-four-pin-embeddings.pack").read_text(encoding="utf8").splitlines():
    r,star,idx,p,q=line.split()
    witness[(int(r),int(star))]=(int(idx),int(p,36),int(q,36))
assert len(witness)==14740
selected=sorted({v[0] for v in witness.values()})
assert len(selected)==1106
pieces=[];pieceModule={}
for off in range(0,len(selected),20):
    name=f"SingleGram{off//20:03}";pieces.append(name);s=start(["SingleStarTerminals"]);names=[]
    for key in selected[off:off+20]:
        w,scale,fs,ms=catalog[key];k=1+max(map(int,w));n=f"signed{key}"
        cert=f"({{word:={packed(w)},scale:={scale},factors:="+arr(f"({x},{y})" for x,y in fs)+",terms:="+arr(f"({a},[({b},{c})])" for a,b,c in ms)+"} : Certificate)"
        s+=f"\ndef {n} : SignedSix := ⟨{k},{cert},by decide,by decide,by decide⟩\n"
        pieceModule[key]=name;names.append(n)
    write(name,s+end(*names))

def bst(xs):
    if len(xs)==1:return f"(if h={xs[0][0]} then 0x{xs[0][1]} else unlimited)"
    j=len(xs)//2;return f"(if h<{xs[j][0]} then\n{bst(xs[:j])} else\n{bst(xs[j:])})"
s=start(["SingleStarTerminals"])
s+="def unlimited : Nat := 2^625-1\n"
s+="def fiveHeader (h : Nat) : Nat := "+bst(head)+"\n"
s+="def fiveOrders : List (List Nat) := "+arr(arr(p) for p in itertools.permutations(range(5)))+"\n"
s+="""
structure Case where
  b : Bank
  retained : List Nat
  terminal : List Terminal

def Case.valid (c : Case) : Bool :=
  checked c.b && (agree c.b fiveHeader && terminalsCorrect c.b c.retained c.terminal)
"""
write("SingleStarTables",s+end())

models=[]
for off in range(0,len(bank["five"]),24):
    num=off//24;name=f"SingleModel{num:03}";models.append(name);s=start(["SingleStarTables"])
    s+=f"def model{num} : List Nat := "+arr(packed(w) for w in bank["five"][off:off+24])+"\n"
    s+=f"theorem model{num}ok : model{num}.all (modelValid fiveHeader fiveOrders)=true := by decide\n"
    write(name,s+end("model"+str(num)+"ok"))
def concat(xs):
    if len(xs)==1:return xs[0]
    j=len(xs)//2;return f"({concat(xs[:j])} ++ {concat(xs[j:])})"
s=start(models);ns=list(range(len(models)))
s+="def allFive := "+concat(["model"+str(i) for i in ns])+"\n"
s+="theorem allFive_valid : allFive.all (modelValid fiveHeader fiveOrders)=true := by\n  simp [allFive,List.all_append,"+",".join("model"+str(i)+"ok" for i in ns)+"]\n"
write("SingleModelAll",s+end("allFive_valid"))

proofs=[];leafPages=[]
for r,root in enumerate(masks):
    seq=order[r]["order"]
    buckets=[[] for _ in range(8)]
    for bits,mask in root["cuts"]:
        p=[i for i in range(7) if bits>>i&1];dep=max(seq.index(i) for i in p)+1
        buckets[dep].append(f"⟨{arr(p)},0x{mask}⟩")
    keep={int(s[:-1]) for s in bank["seven"][r]["one"]}
    vals=sorted(keep|{v for j,v in witness if j==r},key=lambda h:tuple(h//5**i%5 for i in seq))
    assert len(vals)==root["passing"]
    tbl=f"SinglePrefix{r:02}";s=start(["SingleStarTables","SevenAnchorPairs"])
    s+=f"def prefix{r} : Bank := ⟨Erdos132.SevenAnchorPairs.b{r}.original,{arr(seq)},"+arr(arr(a) for a in buckets)+","+arr(vals)+"⟩\n"
    s+=f"theorem prefix{r}ok : checked prefix{r}=true := by decide\n"
    s+=f"theorem masks{r}ok : agree prefix{r} fiveHeader=true := by decide\n"
    write(tbl,s+end("prefix"+str(r)+"ok","masks"+str(r)+"ok"))
    parts=[]
    for off in range(0,len(vals),64):
        ns1=vals[off:off+64];idp=off//64;name=f"SingleTerminal{r:02}P{idp:03}";parts.append(name);leafPages.append(name)
        use=set();items=[]
        for v in ns1:
            if v in keep:items.append(f".kept {v}")
            else:
                t,a,b=witness[(r,v)];use.add(pieceModule[t]);items.append(f".rejected {v} signed{t} {a} {b}")
        out=start([tbl]+sorted(use));out+=f"def terminal{r}_{idp} : List Terminal := "+arr(items)+"\n"
        out+=f"theorem term{r}_{idp}ok : terminal{r}_{idp}.all (Terminal.correct prefix{r} Erdos132.SevenAnchorPairs.b{r}.stars)=true := by decide\n"
        write(name,out+end(f"term{r}_{idp}ok"))
    s=start(parts);terms=[f"terminal{r}_{i}" for i in range(len(parts))]
    s+=f"def terminalBank{r} : List Terminal := "+concat(terms)+"\n"
    s+=f"theorem terminal{r}ok : terminalsCorrect prefix{r} Erdos132.SevenAnchorPairs.b{r}.stars terminalBank{r}=true := by\n"
    s+=f"  apply Bool.and_eq_true_iff.mpr\n  constructor\n  · decide\n  · simp [terminalBank{r},List.all_append,"+",".join(f"term{r}_{i}ok" for i in range(len(parts)))+"]\n"
    s+=f"def modelCase{r} : Case := ⟨prefix{r},Erdos132.SevenAnchorPairs.b{r}.stars,terminalBank{r}⟩\n"
    s+=f"theorem case{r}ok : modelCase{r}.valid=true := by simp [modelCase{r},Case.valid,prefix{r}ok,masks{r}ok,terminal{r}ok]\n"
    name=f"SingleCase{r:02}";proofs.append(name);write(name,s+end("case"+str(r)+"ok"))

s=start(["SingleModelAll"]+proofs)
s+="def representedCases : List Case := "+arr("modelCase"+str(r) for r in range(len(masks)))+"\n"
s+="theorem allCases_valid : representedCases.all Case.valid=true := by\n  simp [representedCases,"+",".join("case"+str(r)+"ok" for r in range(len(masks)))+"]\n"
s+=r'''
theorem all_single_stars (c : Case) (hc : c∈representedCases) (labels : Nat → Nat)
    (bound : ∀ i,labels i<5) (possible : ∀ j<7,pass c.b (j+1) (path c.b labels (j+1))
        (labels (c.b.order[j]?.getD 0))=true) :
    path c.b labels 7∈c.retained ∨ ∃ w : SignedSix,∃ sites colors,
      Erdos132.PackedSubword.accepts 8 5 6 w.k (word8 c.b (path c.b labels 7)) w.cert.word sites colors=true := by
  obtain ⟨ok,rest⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp allCases_valid c hc)
  exact survives_or_excluded c.b ok c.retained c.terminal (Bool.and_eq_true_iff.mp rest).2 labels bound possible
'''
write("SingleStarComplete",s+end("allCases_valid","all_single_stars"))
plan={"pieces":pieces,"models":models,"prefix":[f"SinglePrefix{i:02}" for i in range(36)],
      "terminals":leafPages,"cases":proofs}
(output/"plan.json").write_text(json.dumps(plan),encoding="utf8")
print(json.dumps({key:len(x) for key,x in plan.items()}))
