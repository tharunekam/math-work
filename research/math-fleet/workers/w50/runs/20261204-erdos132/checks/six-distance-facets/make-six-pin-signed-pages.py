"""Render kernel statements for every signed equation and every projective site/color restriction."""
import json
import sys
from pathlib import Path

packet, work = map(Path,sys.argv[1:])
work.mkdir(exist_ok=True,parents=True)
def lines(file):
    return [s for s in (packet/file).read_text(encoding="utf8").splitlines() if s]
def pack(values,radix):
    return sum(v*radix**i for i,v in enumerate(values))
def digits(value,n,radix):
    return [(value//radix**i)%radix for i in range(n)]
def code(word):
    return pack(list(map(int,word)),8)
def parse(line):
    word,scale,fs,ts=line.split(":")
    factors=[divmod(int(v,36),8) for v in fs.split(".")]
    terms=[tuple(int(v,36) for v in t.split("/")) for t in ts.split(",")]
    return word,int(scale,36),factors,terms
def tree(items):
    if len(items)==1:return items[0]
    mid=len(items)//2
    return f"({tree(items[:mid])} ++ {tree(items[mid:])})"
def write(name,imports,body,audits):
    head="".join(f"import {module}\n" for module in sorted(set(imports)))
    pre="\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\nnamespace Erdos132.SixPinSigned\n"
    post="\nend Erdos132.SixPinSigned\n"+"".join("#print axioms Erdos132.SixPinSigned."+a+"\n" for a in audits)
    (work/(name+".lean")).write_text(head+pre+body+post,encoding="utf8",newline="\n")
def edge(n,a,b):
    if a>b:a,b=b,a
    return a*(2*n-a-1)//2+b-a-1
def extend(base,stars,join):
    n=6+len(stars)
    return [base[edge(6,i,j)] if j<6 else (stars[j-6]//5**i)%5 if i<6 else join for i in range(n) for j in range(i+1,n)]
words=list(dict.fromkeys(lines("six-pin-single-target-words.txt")+lines("six-pin-pair-target-words.txt")))
certs={}
for name in ["single-cubic-1","single-cubic-2","single-cubic-3","single-cubic-4","single-quartic-1","single-quintic"]:
    for line in lines("six-pin-grams/"+name+".gram"):
        row=parse(line)
        certs[row[0]]=row
for line in lines("six-pin-grams/pair-first.jsonl"):
    c=json.loads(line)
    row=c["word"],int(c["scale"]),c["factors"],[(a,b,int(z)) for a,b,z in c["terms"]]
    certs.setdefault(row[0],row)
assert len(words)==5974 and set(words)==set(certs)
sources=[]
for start in range(0,len(words),24):
    page=start//24
    name=f"SixPinGram{page:03}"
    body=[];audits=[]
    for i in range(start,min(start+24,len(words))):
        w,scale,factors,terms=certs[words[i]]
        assert len(set(w))==5 and scale!=0
        n=next(m for m in [6,7,8] if m*(m-1)//2==len(w))
        fs=",".join(f"({a},{b})" for a,b in factors)
        ts=",".join(f"({a},[({b},{c})])" for a,b,c in terms)
        body.append(f"def src{i} : Source := ⟨{n},{{ word := {code(w)}, scale := {scale}, factors := [{fs}], terms := [{ts}] }}⟩")
        audits.append(f"pass{i}")
        body.append(f"theorem pass{i} : src{i}.valid = true := by decide")
    write(name,["SixPinSigned"],"\n".join(body)+"\n",audits)
    sources.append(name)
banks=json.loads((packet/"six-pin-banks.json").read_text(encoding="utf8"))
records=[]
for shard in range(1,7):
    for line in lines(f"six-pin-maps/charts-{shard}.pack"):
        case,idx,sites,hues=line.split("/")
        r,stars,*value=case.split(":")
        r=int(r);sts=list(map(int,stars.split(".")));value=int(value[0]) if value else 0
        word=extend(list(map(int,banks[r]["base"])),sts,value)
        i=int(idx,36);n=6+len(sts)
        inner=words[i];m=next(j for j in [6,7,8] if j*(j-1)//2==len(inner))
        s=digits(int(sites,36),m,16);h=digits(int(hues,36),5,8)
        assert len(set(s))==m and max(s)<n and len(set(h))==5 and max(h)<5
        assert [word[edge(n,s[a],s[b])] for a in range(m) for b in range(a+1,m)]==[h[int(c)] for c in inner]
        records.append((i,n,pack(word,8),pack(s,16),pack(h,16)))
assert len(records)==78045
records.sort()
pages=[]
for start in range(0,len(records),160):
    page=start//160
    name=f"SixPinMaps{page:03}"
    rows=records[start:start+160]
    used=sorted({r[0] for r in rows})
    t=f"maps{page}"; valid=f"valid{page}"; signed=f"signed{page}"
    body=f"def {t} : List Lift := [\n"+",\n".join(f"  ⟨{n},{w},src{i},{s},{h}⟩" for i,n,w,s,h in rows)+"]\n"
    body+=f"theorem {valid} : {t}.all Lift.valid=true := by decide\n"
    body+=f"theorem {signed} : {t}.all (fun r => r.source.valid)=true := by\n  simp only [{t},List.all_cons,List.all_nil,Bool.and_self,"+",".join(f"pass{i}" for i in used)+"]\n"
    write(name,[sources[i//24] for i in used],body,[valid,signed])
    pages.append(name)
groups=[]
for start in range(0,len(pages),30):
    group=start//30;indices=range(start,min(start+30,len(pages)))
    t=f"group{group}";name=f"SixPinGroup{group:02}"
    body=f"def {t} : List Lift := {tree([f'maps{i}' for i in indices])}\n"
    for pred,th in [("Lift.valid","valid"),("(fun r => r.source.valid)","signed")]:
        body+=f"theorem {th}Group{group} : {t}.all {pred}=true := by\n  simp only [{t},List.all_append,Bool.and_self,"+",".join(f"{th}{i}" for i in indices)+"]\n"
    write(name,pages[start:start+30],body,[f"validGroup{group}",f"signedGroup{group}"]);groups.append(name)
ids=range(len(groups))
body=f"def allLifts : List Lift := {tree([f'group{i}' for i in ids])}\n"
for pred,th in [("Lift.valid","valid"),("(fun r => r.source.valid)","signed")]:
    body+=f"theorem {th}All : allLifts.all {pred}=true := by\n  simp only [allLifts,List.all_append,Bool.and_self,"+",".join(f"{th}Group{i}" for i in ids)+"]\n"
write("SixPinAll",groups,body,["validAll","signedAll"])
print(json.dumps({"signed_sources":len(words),"signed_pages":len(sources),"transported_words":len(records),"map_pages":len(pages),"group_pages":len(groups)}))
