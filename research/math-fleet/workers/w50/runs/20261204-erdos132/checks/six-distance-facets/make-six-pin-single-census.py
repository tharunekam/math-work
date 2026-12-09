"""Generate compact kernel checks for a parity shard of the complete 111-root star reducer."""
import json,sys
from collections import defaultdict
from pathlib import Path

packet,work=map(Path,sys.argv[1:3]);parity=int(sys.argv[3])
work.mkdir(parents=True,exist_ok=True)
def lines(path):return (packet/path).read_text(encoding="utf8").splitlines()
def pack(values,base):return sum(value*base**i for i,value in enumerate(values))
def tree(names):
    if len(names)==1:return names[0]
    m=len(names)//2
    return f"({tree(names[:m])} ++ {tree(names[m:])})"
def emit(name,imports,body,check):
    src="".join("import "+k+"\n" for k in sorted(set(imports)))+"\nset_option maxHeartbeats 0\nset_option maxRecDepth 400000\nnamespace Erdos132.SixPinRules\n"+body
    src+="\nend Erdos132.SixPinRules\n"+"".join("#print axioms Erdos132.SixPinRules."+q+"\n" for q in check)
    (work/(name+".lean")).write_text(src,encoding="utf8",newline="\n")
words=lines("six-pin-pair-direct/sources.txt")
banks=json.loads((packet/"six-pin-banks.json").read_text(encoding="utf8"))
raw=defaultdict(lambda:defaultdict(list))
for lower in range(0,111,12):
    for line in lines(f"six-pin-star-rules/roots-{lower}-{min(lower+11,110)}.pack"):
        r,mask,tail,i,sites,hues=(int(t,36) for t in line.split("/"))
        if r%2==parity:raw[r][mask].append((tail,i,sites,hues))
used=0;rawtotal=0;rootModules=[];rangePages=[];mapPages=[]
for r,b in enumerate(banks):
    if r%2!=parity:continue
    base=pack(map(int,b["base"]),8);parts=[];capture=[];head=f"SixPinR{r:03}"
    for mask,rs in sorted(raw[r].items()):
        old=[i for i in range(6) if mask>>i&1]
        values=[];bits=0
        for tail,i,sites,hues in sorted(rs):
            word=words[i];n=next(k for k in range(4,8) if k*(k-1)//2==len(word));k=1+max(map(int,word))
            pad=sum(((tail//5**j)%5)*5**p for j,p in enumerate(old))
            hcode=pack(map(int,word),8)
            values.append(f"⟨{mask},{pad},{n},{k},{hcode},{sites},{hues}⟩")
            bits|=1<<tail
        used+=len(values)
        tag=f"{r}_{mask}"
        buf=f"def gg{tag} : Column := ⟨{mask},{bits},[\n  "+",\n  ".join(values)+"]⟩\n"
        buf+=f"theorem groupOK{tag} : (gg{tag}).valid {base}=true := by decide\n"
        capture.append((tag,buf,len(values)))
    chunk=[];mass=0
    def flush():
        global chunk,mass
        p=len(parts);name=head+f"Rules{p:02}";parts.append(name);mapPages.append(name)
        emit(name,["SixPinRuleCensus"],"\n".join(x[1] for x in chunk),["groupOK"+x[0] for x in chunk]);chunk=[];mass=0
    for rec in capture:
        if chunk and mass+rec[2]>300:flush()
        chunk.append(rec);mass+=rec[2]
    if chunk:flush()
    tags=[w[0] for w in capture];allcols=",".join("gg"+t for t in tags);bname=f"single{r}"
    decl=f"def {bname} : SingleBank := ⟨{base},[{','.join(b['base'])}],[{','.join(map(str,b['stars']))}],[{allcols}]⟩\n"
    eq=f"layout{r}";decl+=f"theorem {eq} : {bname}.valid=true := by\n  simp only [SingleBank.valid,{bname},List.all_cons,List.all_nil,Bool.and_self,"+",".join("groupOK"+t for t in tags)+"]\n"
    tbl=head+"Layout";emit(tbl,parts,decl,[eq]);rootModules.append(tbl)
    rangeTheorems=[]
    for block in range(5):
        name=head+f"Scan{block:02}";facts=[];bodies=[]
        for window in range(5*block,5*block+5):
            start=625*window;th=f"range{r}_{window}"
            bodies.append(f"theorem {th} : ((List.range 625).map (fun i=>i+{start})).all {bname}.covers=true := by decide\n")
            facts.append(th);rangeTheorems.append((name,th,start))
        emit(name,[tbl],"\n".join(bodies),facts);rangePages.append(name)
    finish=head+"All";targets=[t for _,t,_ in rangeTheorems]
    nums=[f"((List.range 625).map (fun i=>i+{start}))" for _,_,start in rangeTheorems]
    finishBody=f"theorem complete{r} : {bname}.exhausts=true := by\n  unfold SingleBank.exhausts\n  rw [coverageRanges]\n  simp only [List.all_append,Bool.and_self,"+",".join(targets)+"]\n"
    emit(finish,["SixPinCoverageRanges"]+[n for n,_,_ in rangeTheorems],finishBody,[f"complete{r}"])
    rawtotal+=15625
nums=[f"((List.range 625).map (fun i=>i+{i*625}))" for i in range(25)]
def range_proof(start,blocks):
    if blocks==1:
        return f"(shiftedRange {625*start} 625)"
    left=blocks//2
    first=range_proof(start,left)
    second=range_proof(start+left,blocks-left)
    joined=f"(congrArg₂ List.append {first} {second})"
    append=f"(List.range'_append_1 (s := {625*start}) (m := {625*left}) (n := {625*(blocks-left)}))"
    return f"({joined}.trans {append})"
rangeBody="""private theorem shiftedRange (start count : Nat) :
    (List.range count).map (fun i => i + start) = List.range' start count := by
  calc
    (List.range count).map (fun i => i + start) =
        (List.range count).map (fun i => start + i) :=
      congrArg (fun f : Nat → Nat => (List.range count).map f)
        (funext fun i => Nat.add_comm i start)
    _ = List.range' start count :=
      (List.range'_eq_map_range (s := start) (n := count)).symm

"""
rangeBody+="theorem coverageRanges : List.range 15625="+tree(nums)+" := by\n"
rangeBody+="  calc\n    List.range 15625 = List.range' 0 15625 := List.range_eq_range'\n"
rangeBody+="    _ = "+tree(nums)+" := "+range_proof(0,25)+".symm\n"
emit("SixPinCoverageRanges",["SixPinRuleCensus"],rangeBody,["coverageRanges"])
print(json.dumps({"parity":parity,"rules":used,"raw_stars":rawtotal,"roots":len(rootModules),"rule_pages":len(mapPages),"range_pages":len(rangePages)}))
