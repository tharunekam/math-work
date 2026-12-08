"""Expand the compact seven-site certificates into stock Lean declarations and finite conjunctions."""
from pathlib import Path
import json, sys
packed_file, dest = Path(sys.argv[1]), Path(sys.argv[2])
dest.mkdir(parents=True,exist_ok=True)
lines=packed_file.read_text(encoding="utf8").splitlines()
packs=json.loads(next(l[9:] for l in lines if l.startswith("# packed=")))
rows=[l for l in lines if l and not l.startswith("#")]
assert len(rows)==5070 and len(packs)==50
def parse(line):
    word,scale,fs,ts=line.split(":")
    n=next(n for n in range(4,8) if n*(n-1)//2==len(word))
    k=max(map(int,word))+1
    code=sum(int(x)<<(3*i) for i,x in enumerate(word))
    factors=[divmod(int(v,36),8) for v in fs.split(".")]
    terms=[]
    for s in ts.split(","):
        a=s.split("/")
        marker,coeff=packs[int(a[0],36)],int(a[1],36)
        monomial=int(a[2],36) if len(a)==3 else 1
        terms.append(f"({marker},[({monomial},{coeff})])")
    fact=",".join(f"({a},{b})" for a,b in factors)
    cert=f"({{ word := {code}, scale := {int(scale,36)}, factors := [{fact}], terms := [{','.join(terms)}] }} : Certificate)"
    return f"({n},{k},{cert})"
count=32
page_names=[]
for start in range(0,len(rows),count):
    i=start//count
    name=f"FourHueGramPage{i:03}"
    prefix="import ReflectedGramCore\n\nnamespace Erdos132.FourHueRoot\nopen Erdos132.ReflectedPattern\n"
    content=prefix+f"\ndef rows{i:03} : List (Nat × Nat × Certificate) := [\n  "+",\n  ".join(map(parse,rows[start:start+count]))+"]\n"
    content+=f"\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\ntheorem checked{i:03} : rows{i:03}.all (fun t => checked t.1 t.2.1 t.2.2)=true := by decide\n"
    content+=f"\nend Erdos132.FourHueRoot\n#print axioms Erdos132.FourHueRoot.checked{i:03}\n"
    (dest/(name+".lean")).write_text(content,encoding="utf8",newline="\n")
    page_names.append(name)
def expression(names):
    if len(names)==1:return names[0]
    mid=len(names)//2
    return "("+expression(names[:mid])+" ++ "+expression(names[mid:])+")"
ids=list(range(len(page_names)))
result="\n".join("import "+p for p in page_names)+"\n\nnamespace Erdos132.FourHueRoot\nopen Erdos132.ReflectedPattern\n"
result+="\ndef allRows := "+expression([f"rows{i:03}" for i in ids])+"\n"
result+="\nset_option maxRecDepth 50000 in\nset_option maxHeartbeats 0 in\ntheorem all_checked : allRows.all (fun t => checked t.1 t.2.1 t.2.2)=true := by\n"
result+="  simp only [allRows,List.all_append,"+",".join(f"checked{i:03}" for i in ids)+",Bool.and_self]\n"
result+="\nend Erdos132.FourHueRoot\n#print axioms Erdos132.FourHueRoot.all_checked\n"
(dest/"FourHueGramAll.lean").write_text(result,encoding="utf8",newline="\n")
print(json.dumps({"rows":len(rows),"pages":len(page_names),"first":page_names[0],"last":page_names[-1]}))
