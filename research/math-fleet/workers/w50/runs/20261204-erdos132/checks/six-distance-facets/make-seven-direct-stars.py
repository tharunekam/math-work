"""Build kernel checks for all seven-pin partial stars and their signed source links."""
from collections import defaultdict
from pathlib import Path
import json,sys
packet,work=map(Path,sys.argv[1:])
work.mkdir(parents=True,exist_ok=True)
def lines(p):return (packet/p).read_text(encoding="utf8").splitlines()
def gram(p):return [l.split(":")[0] for l in lines(p) if l and not l.startswith("#")]
def packed(w):return sum(int(c)<<(3*i) for i,c in enumerate(w))
def tree(a,op):
    if len(a)==1:return a[0]
    m=len(a)//2;return op(tree(a[:m],op),tree(a[m:],op))
def ands(ps):
    return "⟨"+",".join([*ps,"True.intro"])+"⟩" if ps else "True.intro"
def emit(mod,imports,body,names,ns="Erdos132.SevenPinDirect"):
    pre="".join("import "+i+"\n" for i in sorted(set(imports)))
    pre+="\nset_option maxHeartbeats 0\nset_option maxRecDepth 400000\nnamespace "+ns+"\n"
    end="\nend "+ns+"\n"+"".join("#print axioms "+ns+"."+k+"\n" for k in names)
    (work/(mod+".lean")).write_text(pre+"\n".join(body)+end,encoding="utf8",newline="\n")
words=lines("seven-star-direct/sources.txt")
previous=lines("six-pin-pair-direct/sources.txt")
direct=list(dict.fromkeys(lines("six-pin-single-target-words.txt")+lines("six-pin-pair-target-words.txt")))
lower=gram("four-hue-seven.gram");upper=gram("anchored-five-hue.gram")
assert len(words)==11324 and words[:11151]==previous
mass=[14]*510
for l in lines("anchored-inclusions.pack"):
    if l and not l.startswith("#"):mass[int(l.split()[3])]+=1
parts=[[] for _ in range(48)];weight=[0]*48
for i in sorted(range(510),key=lambda x:-mass[x]):
    k=min(range(48),key=weight.__getitem__);parts[k].append(i);weight[k]+=mass[i]
provider={}
for page,ix in enumerate(parts):
    for slot,i in enumerate(sorted(ix)):provider[upper[i]]=("Upper",page,slot)
for i,w in enumerate(lower):provider[w]=("Lower",i//32,i%32)
for i,w in enumerate(direct):provider[w]=("Direct",i//24,i)
extra=defaultdict(list);where={}
for i,w in enumerate(words):
    kind,page,slot=provider[w]
    if i<len(previous):where[i]=f"SixPinDenied{kind}{page:03}"
    else:
        where[i]=f"SevenExtraDeny{kind}{page:03}"
        extra[kind,page].append((i,w,slot))
arity={n*(n-1)//2:n for n in range(4,9)}
for (kind,page),rows in extra.items():
    ns="Erdos132.FourHueRoot" if kind=="Lower" else "Erdos132.AnchorObstructions"
    m=f"{page:03}";inputModule=("FourHueGramPage" if kind=="Lower" else "AnchorObstructionPage")+m
    source=ns+"."+("rows" if kind=="Lower" else "upper")+m;good=ns+"."+("checked" if kind=="Lower" else "valid")+m
    body=[];names=[]
    for i,w,slot in rows:
        n,k=arity[len(w)],1+max(map(int,w));nme=f"deny{i}";names.append(nme)
        fx=f"(⟨{slot},by decide⟩ : Fin {source}.length)"
        passRow=f"(at_index {source} {good} {fx})"
        cert="cell.2.2" if kind=="Lower" else "cell.cert"
        passed=passRow if kind=="Lower" else f"({ns}.checked_of_valid cell {passRow})"
        body.append(f"theorem {nme} : Denied {n} {k} {packed(w)} := by\n  let cell:={source}.get {fx}\n  exact from_signed (n:={n}) (k:={k}) (by decide) {cert} rfl {passed}\n")
    emit(where[rows[0][0]],["SixPinExcluded",inputModule],body,names,"Erdos132.SixPinExcluded")
roots=json.loads((packet/"seven-anchor-word-banks.json").read_text(encoding="utf8"))["seven"]
data=defaultdict(lambda:defaultdict(list))
for path in sorted((packet/"seven-star-direct").glob("*.pack")):
    for l in path.read_text(encoding="utf8").splitlines():
        r,m,t,i,s,h=(int(z,36) for z in l.split("/"))
        data[r][m].append((t,i,s,h))
windows=[f"((List.range 625).map (fun i=>i+{625*j}))" for j in range(125)]
add=lambda x,y:f"({x} ++ {y})"
emit("SevenDirectRanges",["PinReducer"],["theorem windows : List.range 78125="+tree(windows,add)+" := by decide"],["windows"])
usages=0;scanCount=0;numericRoots=[];physicalRoots=[]
for r,b in enumerate(roots):
    stem=f"SevenDirectR{r:02}";base=packed(b["word"]);keep=[int(v.split(":")[0]) for v in b["one"]]
    masks=sorted(data[r]);groups=[];chunk=[];weight=0
    for mask in masks:
        mass=len(data[r][mask])
        if chunk and weight+mass>300:groups.append(chunk);chunk=[];weight=0
        chunk.append(mask);weight+=mass
    if chunk:groups.append(chunk)
    numPages=[];denPages=[]
    for ix,ms in enumerate(groups):
        num=stem+f"Rules{ix:02}";den=stem+f"Excluded{ix:02}";numPages.append(num);denPages.append(den)
        a=[];bb=[];nf=[];df=[];deps=["SixPinExcluded",num]
        for m in ms:
            pins=[i for i in range(7) if m>>i&1];bits=0;values=[];certs=[]
            for tail,id,sites,hues in sorted(data[r][m]):
                w=words[id];n=arity[len(w)];k=1+max(map(int,w));pad=sum((tail//5**j%5)*5**i for j,i in enumerate(pins))
                values.append(f"⟨{m},{pad},{n},{k},{packed(w)},{sites},{hues}⟩")
                bits|=1<<tail;deps.append(where[id]);certs.append(f"Erdos132.SixPinExcluded.deny{id}")
            usages+=len(values);col=f"g{r}_{m}";fact=f"valid{r}_{m}";no=f"no{r}_{m}"
            a.append(f"def {col} : Erdos132.SixPinRules.Column := ⟨{m},0x{bits:x},[\n  "+",\n  ".join(values)+"]⟩")
            a.append(f"theorem {fact} : Erdos132.PinReducer.checkedColumn 7 {base} {col}=true := by decide")
            bb.append(f"theorem {no} : Erdos132.SixPinExcluded.columnDenied {col} :=\n  "+ands(certs))
            nf.append(fact);df.append(no)
        emit(num,["PinReducer"],a,nf);emit(den,deps,bb,df)
    bnk=f"bank{r}";cols=[f"g{r}_{m}" for m in masks];checks=[f"valid{r}_{m}" for m in masks]
    tab=stem+"Layout";fact=f"layout{r}"
    emit(tab,numPages,[f"def {bnk} : Erdos132.PinReducer.Bank := ⟨7,{base},["+",".join(b["word"])+"],["+",".join(map(str,keep))+"],["+",".join(cols)+"]⟩",
       f"theorem {fact} : {bnk}.checked=true := by\n  simp only [Erdos132.PinReducer.Bank.checked,{bnk},List.all_cons,List.all_nil,Bool.and_self,"+",".join(checks)+"]"],[fact])
    pf=[];imports=[]
    for start in range(0,125,10):
        name=stem+f"Scan{start//10:02}";imports.append(name);body=[];aud=[]
        for j in range(start,min(125,start+10)):
            th=f"scan{r}_{j}";body.append(f"theorem {th} : {windows[j]}.all {bnk}.covers=true := by decide");aud.append(th);pf.append(th);scanCount+=1
        emit(name,[tab],body,aud)
    end=stem+"All";numericRoots.append(end);complete=f"complete{r}"
    emit(end,["SevenDirectRanges"]+imports,[f"theorem {complete} : {bnk}.exhausts=true := by\n  change (List.range 78125).all {bnk}.covers=true\n  rw [windows]\n  simp only [List.all_append,Bool.and_self,"+",".join(pf)+"]"],[complete])
    final=stem+"Physical";physicalRoots.append(final);neg=f"excluded{r}";physical=f"retain{r}"
    body=[f"theorem {neg} : Erdos132.SixPinExcluded.Every Erdos132.SixPinExcluded.columnDenied {bnk}.columns :=\n  "+
          ands([f"no{r}_{m}" for m in masks]),
          f"theorem {physical} {{s : Nat}} (small : s<78125) (light : {bnk}.light s=true) (model : Erdos132.PinReducer.Model 7 {base} s) : s∈{bnk}.kept := by\n"
          f"  apply Erdos132.PinReducer.retain {fact} {complete} ?_ small light model\n  intro g hg r hr\n"
          f"  exact Erdos132.SixPinExcluded.Every.member (Erdos132.SixPinExcluded.Every.member {neg} hg) hr"]
    emit(final,[end,"PinReducerGeometry","SixPinExcluded"]+denPages,body,[neg,physical])
assert len(roots)==36 and usages==97642 and scanCount==4500
print(json.dumps({"roots":len(roots),"rules":usages,"raw_stars":36*78125,"windows":scanCount,"new_signed_words":len(words)-len(previous)}))
