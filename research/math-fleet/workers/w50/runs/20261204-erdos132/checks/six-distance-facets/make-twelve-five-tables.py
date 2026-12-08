"""Build the seven-to-twelve physical classification certificates in stock Lean."""
from collections import defaultdict
from itertools import product
from pathlib import Path
import json,re,sys

packet,output=map(Path,sys.argv[1:3])
output.mkdir(parents=True,exist_ok=True)
def ls(path):return (packet/path).read_text(encoding="utf8").splitlines()
def pack(word):return sum(int(c)<<(3*i) for i,c in enumerate(word))
def arr(xs):return "#["+ ",".join(map(str,xs))+"]"
def seq(xs):return "["+ ",".join(map(str,xs))+"]"
def conjunction(xs):return "⟨"+",".join([*xs,"True.intro"])+"⟩" if xs else "True.intro"
def tree(xs,join,empty):
    if not xs:return empty
    if len(xs)==1:return xs[0]
    n=len(xs)//2
    return join(tree(xs[:n],join,empty),tree(xs[n:],join,empty))
def cat(xs):return tree(xs,lambda x,y:f"({x} ++ {y})","[]")
def andcat(xs):return tree(xs,lambda x,y:f"(Erdos132.SixPinExcluded.Every.append {x} {y})","True.intro")
def emit(name,deps,body,marks):
    head="".join(f"import {m}\n" for m in sorted(set(deps)))
    head+="\nset_option maxHeartbeats 0\nset_option maxRecDepth 400000\nnamespace Erdos132.TwelveFiveTables\n"
    end="\nend Erdos132.TwelveFiveTables\n"+"".join(f"#print axioms Erdos132.TwelveFiveTables.{t}\n" for t in marks)
    (output/(name+".lean")).write_text(head+"\n".join(body)+end,encoding="utf8",newline="\n")

roots=json.loads((packet/"seven-anchor-word-banks.json").read_text(encoding="utf8"))["seven"]
sources=ls("seven-star-direct/sources.txt")
target="001122330114133123012311332021230342100343201201101101101102120111"
p5=[5**i for i in range(8)]
states=[bytearray(78125) for _ in roots]
masks=defaultdict(set)
for path in sorted((packet/"seven-star-direct").glob("*.pack")):
    for line in path.read_text(encoding="utf8").splitlines():
        r,m,tail,*_=map(lambda x:int(x,36),line.split("/"));masks[r].add(m)
        active=[i for i in range(7) if m>>i&1]
        free=[i for i in range(7) if not m>>i&1]
        pad=sum((tail//(5**j)%5)*p5[i] for j,i in enumerate(active))
        for values in product(range(5),repeat=len(free)):
            states[r][pad+sum(x*p5[i] for i,x in zip(free,values))]=1

stars=[[i for i,z in enumerate(row) if not z] for row in states]
assert sum(map(len,stars))==249
def readrows(name):return [tuple(int(x,36) for x in line.split("/")) for line in ls("twelve-five/"+name+".pack")]
pairRows=defaultdict(list)
for r,a,b,h,ident,ps,cs in readrows("pairs"):pairRows[r].append((a,b,h,ident,ps,cs))
allFinal=readrows("final")
assert len(allFinal)==6186 and sum(map(len,pairRows.values()))==6115
sourcesAt={}
for f in sorted([*output.glob("SixPinDenied*.lean"),*output.glob("SevenExtraDeny*.lean")]):
    for mark in re.findall(r"^theorem deny(\d+)\b",f.read_text(encoding="utf8"),re.M):sourcesAt[int(mark)]=f.stem
assert len(sourcesAt)==len(sources), "run the existing six- and seven-pin signed source generators first"
def inclusion(word,ps,cs):
    n=next(k for k in range(4,13) if k*(k-1)//2==len(word))
    return f"⟨{n},{1+max(map(int,word))},{pack(word)},{ps},{cs}⟩"

position=0
for r,R in enumerate(roots):
    prefix=f"TwelveFiveR{r:02}"
    ids=stars[r];n=len(ids);lookup={a:i for i,a in enumerate(ids)}
    options=[0]*(n*n)
    for i in range(n):
        for j in range(i+1,n):options[i*n+j]=31
    address=[0]*(n*n*5)
    paired=[]
    for z,(s,t,h,ident,ps,cs) in enumerate(pairRows[r]):
        i,j=lookup[s],lookup[t];key=i*n+j
        assert options[key]>>h&1
        options[key]^=1<<h;address[key*5+h]=1+z
        paired.append((f"⟨{i},{j},{h},{inclusion(sources[ident],ps,cs)}⟩",ident))
    b=f"grid{r}"
    emit(prefix+"Data",["TwelveFiveTables"],[f"def {b} : Bank := ⟨{pack(R['word'])},{arr(ids)},{arr(options)}⟩"],[])
    terminals=[]
    def visit(start,vs,cs):
        global position
        if len(vs)==5:
            at,tag,ident,ps,colors=allFinal[position]
            assert at==position;position+=1
            row=f"(⟨{seq(vs)},{seq(cs)}⟩,⟨{'true' if tag else 'false'},{inclusion(target if tag else sources[ident],ps,colors)}⟩)"
            terminals.append((row,None if tag else ident));return
        for j in range(start,n):
            opt=[[h for h in range(5) if options[i*n+j]>>h&1] for i in vs]
            for choices in product(*opt):
                slot=sum(h*p5[i] for i,h in enumerate(choices))
                visit(j+1,[*vs,j],[*cs,slot])
    visit(0,[],[])
    if not pairRows[r] and not terminals:assert n<=1 or n<5
    allParts={}
    for kind,records,typ in [("P",paired,"Paired"),("F",terminals,"State × Final")]:
        labels=[]
        for number,start in enumerate(range(0,len(records),64)):
            page=prefix+kind+f"{number:03}";name=f"{kind.lower()}{r}_{number}"
            chunk=records[start:start+64]
            if kind=="P":
                good=f"fun j=>j.checked {b}"
                impossible="fun j=>Forbidden j.certificate"
                certs=[f"Erdos132.SixPinExcluded.deny{i}" for _,i in chunk]
            else:
                good=f"fun r=>(r.2 : Final).checked (word {b} r.1)"
                impossible="fun r=>r.2.positive=false → Forbidden r.2.certificate"
                certs=[f"(fun _=>Erdos132.SixPinExcluded.deny{i})" if i is not None else "(by intro h;cases h)" for _,i in chunk]
            num=page+"Rows";neg=page+"Denied"
            emit(num,[prefix+"Data"],[f"def {name} : List ({typ}) := "+seq([z for z,_ in chunk]),
              f"theorem {name}check : {name}.all ({good})=true := by decide"],[name+"check"])
            emit(neg,[num,"TwelveFiveCertificate",*(sourcesAt[i] for _,i in chunk if i is not None)],
              [f"theorem {name}no : Erdos132.SixPinExcluded.Every ({impossible}) {name} :=\n  "+conjunction(certs)],[name+"no"])
            labels.append((num,neg,name))
        allParts[kind]=labels
    pp,ff=allParts["P"],allParts["F"]
    ep=f"evidence{r}";pL=f"allPairs{r}";fL=f"allFinal{r}"
    numeric=prefix+"Index";physical=prefix+"Final"
    body=[f"def {pL} : List Paired := "+cat([s for _,_,s in pp]),
          f"def {fL} : List (State × Final) := "+cat([s for _,_,s in ff]),
          f"def {ep} : Evidence := ⟨{b},{pL}.toArray,{arr(address)},{fL}⟩",
          f"theorem masks{r} : allPairs {ep}=true := by decide",
          f"theorem exhaust{r} : atDepth {b} 5={fL}.map Prod.fst := by decide"]
    for labs,ln,label,check in [(pp,pL,f"pairsChecked{r}",f"fun j=>j.checked {b}"),
                                (ff,fL,f"finalChecked{r}",f"fun v=>(v.2 : Final).checked (word {b} v.1)")]:
        certs=[s+"check" for _,_,s in labs]
        proof="by simp only ["+",".join([ln,"List.all_append","List.all_nil","Bool.and_self",*certs])+"]" if certs else "rfl"
        body.append(f"theorem {label} : {ln}.all ({check})=true := {proof}")
    emit(numeric,[prefix+"Data","TwelveFivePhysicalTables",*(num for num,_,s in pp+ff)],body,
        [f"masks{r}",f"exhaust{r}",f"pairsChecked{r}",f"finalChecked{r}"])
    actual=[f"theorem pairsDenied{r} : Erdos132.SixPinExcluded.Every (fun j=>Forbidden j.certificate) {pL} :=\n  "+
            andcat([s+"no" for _,_,s in pp]),
            f"theorem finalDenied{r} : Erdos132.SixPinExcluded.Every (fun v=>v.2.positive=false → Forbidden v.2.certificate) {fL} :=\n  "+
            andcat([s+"no" for _,_,s in ff]),
            f"theorem certified{r} : Certified {ep} := by\n  refine ⟨masks{r},?_,?_,exhaust{r},?_,?_⟩\n"+
            f"  · apply array_all\n    simpa only [{ep},List.toList_toArray] using pairsChecked{r}\n"+
            f"  · apply array_members\n    simpa only [{ep},List.toList_toArray] using pairsDenied{r}\n"+
            f"  · exact List.all_eq_true.mp finalChecked{r}\n"+
            f"  · exact Erdos132.SixPinExcluded.Every.member finalDenied{r}"]
    emit(physical,[numeric,"TwelveFiveCertificate",*(neg for _,neg,s in pp+ff)],actual,
      [f"pairsDenied{r}",f"finalDenied{r}",f"certified{r}"])
assert position==len(allFinal)
print(json.dumps({"roots":36,"retained":sum(map(len,stars)),"signed_pairs":6115,"terminal_rows":position,
  "generated_modules":len(list(output.glob("TwelveFiveR*.lean")))}))
