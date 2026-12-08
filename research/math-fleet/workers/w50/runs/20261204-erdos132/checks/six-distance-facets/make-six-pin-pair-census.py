"""Render all 6,149 pair banks and their literal signed physical witnesses."""
from collections import defaultdict
from pathlib import Path
import json,sys
packet,work=map(Path,sys.argv[1:])
work.mkdir(parents=True,exist_ok=True)
def lines(path):return (packet/path).read_text(encoding="utf8").splitlines()
def pack(s):return sum(int(v)<<(3*i) for i,v in enumerate(s))
def tree(a):
    if len(a)==1:return a[0]
    m=len(a)//2
    return f"({tree(a[:m])} ++ {tree(a[m:])})"
def emit(name,imports,body,audits):
    prefix="".join("import "+i+"\n" for i in sorted(set(imports)))
    prefix+="\nset_option maxHeartbeats 0\nset_option maxRecDepth 200000\nnamespace Erdos132.SixPinPairCensus\nopen Erdos132.SixPinClique (Bank)\n"
    tail="\nend Erdos132.SixPinPairCensus\n"+"".join("#print axioms Erdos132.SixPinPairCensus."+t+"\n" for t in audits)
    (work/(name+".lean")).write_text(prefix+body+tail,encoding="utf8",newline="\n")
words=lines("six-pin-pair-direct/sources.txt")
roots=json.loads((packet/"six-pin-banks.json").read_text(encoding="utf8"))
records=defaultdict(list)
for shard in range(1,5):
    for l in lines(f"six-pin-pair-direct/exclusions-{shard}.pack"):
        case,source,sites,hues=l.split("/")
        r,ss,h=case.split(":");a,b=map(int,ss.split("."))
        word=words[int(source,36)]
        n=next(n for n in [4,5,6,7,8] if n*(n-1)//2==len(word));k=1+max(map(int,word))
        records[(int(r),a,b)].append((int(h),n,k,pack(word),int(sites,36),int(hues,36)))
size=0;pages=0
for r,b in enumerate(roots):
    stars=b["stars"];groups=[];stem=f"SixPinPair{r:03}"
    rootName=stem+"Base";raw=f"pb{r}"
    rawPairs=",".join("⟨"+",".join(map(str,row))+"⟩" for row in b["pairs"])
    base=f"def {raw} : Bank := ⟨[{','.join(b['base'])}],[{','.join(map(str,stars))}],[{rawPairs}]⟩\n"
    emit(rootName,["SixPinPairCensus"],base,[])
    for a in stars:
        for t in stars:
            if a>=t:continue
            bans=sorted(records[(r,a,t)])
            codes=",".join("⟨"+",".join(map(str,v))+"⟩" for v in bans)
            groups.append(f"⟨{a},{t},[{codes}]⟩");size+=1
    names=[];proofs=[];imports=[]
    for start in range(0,max(1,len(groups)),36):
        page=start//36;name=stem+f"Page{page:02}";decl=f"joins{r}_{page}";fact=f"joinsOK{r}_{page}"
        body=f"def {decl} : List Join := [\n"+",\n".join(groups[start:start+36])+"]\n"
        body+=f"theorem {fact} : {decl}.all (fun g=>g.valid {raw})=true := by decide\n"
        emit(name,[rootName],body,[fact]);pages+=1
        names.append(decl);proofs.append(fact);imports.append(name)
    bank=f"pairBank{r}";fact=f"pairChecked{r}";body=f"def {bank} : Census := ⟨{raw},{tree(names)}⟩\n"
    body+=f"theorem {fact} : {bank}.valid=true := by\n  apply Bool.and_eq_true_iff.mpr\n  refine ⟨by decide,?_⟩\n"
    if len(proofs)==1:body+=f"  exact {proofs[0]}\n"
    else:body+=f"  simp only [{bank},List.all_append,Bool.and_self,"+",".join(proofs)+"]\n"
    emit(stem+"All",imports,body,[fact])
assert size==6149
print(json.dumps({"roots":len(roots),"unordered_pairs":size,"labels":5*size,"signed_lifts":sum(map(len,records.values())),"group_pages":pages}))
