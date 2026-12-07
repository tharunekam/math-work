"""Generate the 23,712 branch certificates from archived, signed input data."""
import hashlib
import json
from pathlib import Path
import sys

src=Path(__file__).resolve().parent
cat,out=map(Path,sys.argv[1:3])
out.mkdir(parents=True,exist_ok=True)
def read(path,pin):
    raw=path.read_bytes()
    assert hashlib.sha256(raw).hexdigest()==pin,str(path)
    return raw.decode()
raw=read(cat,"896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e")
roots={int(i):(f,int(n),w) for i,f,n,w in map(str.split,raw.splitlines())}
roots.update({6000:("K",3,"000"),6001:("K",3,"001"),6002:("K",3,"012")})
levels=json.loads(read(src/"amalgamation.json","5352ed624e19b9ece00300c092919dd3892dd72d671326090cb87659763522ad"))
terms=json.loads(read(src/"physical-terminals.json","95f77f1bc3099ebca6f42f05b544c52317407ecae69fc15330f4a2e511e854bc"))
hashes={"3":"734965ba5d5a1a85a5ad32f9b9164721d014cfaa7f408fdf0088d2f8dc5d5e94","4":"8dfb3cf78a09bf37f149e1dbf7501a37ca29924c2bf96a90b2b74bf801d51922","5":"f70652e87397a88640942c3e4119de98de6327add3f04ae2de95465d10adcba9","6":"bbadab2d7da3583e6665616dbda7f4d2a50b702d5a62c2453cf1c8f6c8974110","7":"91a5428303395a36e0e37ccd483136063a332c13ff0391dfd274325973936449","8":"a0bb963f90449885e87355c2d0782669d0f34f9e600b7f2bba0371b9e5b00eb8"}
anchors={m:json.loads(read(src/"anchors"/("level"+m+".json"),h)) for m,h in hashes.items()}
supplement=len(sys.argv)>3
if supplement:
    extra=Path(sys.argv[3])
    manifest=json.loads(read(extra/"supplement-manifest.json","a0ce6e20292cfeede454918d117355e728567f9e0a0fd988dac990db30591679"))
    for page in manifest["pages"]:
        level=str(page["order"])
        block=json.loads(read(extra/page["name"],page["sha256"]))
        assert set(block).isdisjoint(anchors[level])
        anchors[level].update(block)
def pack(w):
    return sum(int(c)*4**j for j,c in enumerate(w))
def certificate(i,sites,colours):
    assert 0<=i<65536 and len(sites)<=9 and len(colours)==4
    return i+sum(int(a)<<(16+4*j) for j,a in enumerate(sites))+sum(int(a)<<(52+2*j) for j,a in enumerate(colours))
def arr(x):
    return "#["+",".join(map(str,x))+"]"
def ls(x):
    return "["+",".join(map(str,x))+"]"
def grow(m,anchor,row):
    k=0
    output=[]
    for i in range(m+1):
        for j in range(i+1,m+1):
            if j==m:
                output.append(str(row[i]))
            else:
                output.append(anchor[k])
                k+=1
    return "".join(output)
blocks=[]
def output(name,old,code,anchor,parents,slots,back,allowed,ws,charts):
    assert len(ws)==4*len(parents)
    pfx="Erdos132.Amalgamation"
    lines=["module","public import AmalgamationBatch","public section","namespace "+pfx,
           "open Erdos132.Coverage","set_option maxHeartbeats 0","set_option maxRecDepth 100000",
           "@[expose] def "+name+" : Block := {",
           f"  oldSize := {old}, oldCode := {code}, anchorStep := "+str(anchor).lower()+",",
           "  parents := "+arr(parents)+", slots := "+arr(slots)+", back := "+arr(back)+",",
           "  allowed := "+ls(allowed)+", witnesses := "+arr(ws)+" }",
           f"theorem {name}_layout : layoutTest {name}=true := by decide +kernel"]
    for k,(size,total,source,dest,w) in enumerate(charts):
        lines+=[f"theorem {name}_chart{k} : Valid {size} {total} (by decide) {source} {dest} {w} := by decide +kernel"]
    names=[]
    for lo in range(0,len(parents),8):
        width=min(8,len(parents)-lo)
        decl=f"{name}_page{lo}"
        lines+=[f"theorem {decl} : page {name} {lo} {width}=true := by decide +kernel"]
        names.append((lo,width,decl))
    lines += [f"theorem {name}_verified (i : Fin {len(parents)}) (c : Fin 4) :",
              f"    coordinateTest {name} i.val c.val=true ∧ check {name} i.val c.val=true := by",
              "  have bound := i.isLt"]
    for j,(lo,k,decl) in enumerate(names):
        last=(j+1==len(names))
        if not last:
            lines.append(f"  by_cases stop{j} : i.val<{lo+k}")
        start="  " if last else "  · "
        ind="  " if last else "    "
        lines += [start+f"have lower : {lo} ≤ i.val := by omega",
                  ind+f"let z : Fin {k} := ⟨i.val-{lo},by omega⟩",
                  ind+f"have atRow : {lo}+z.val=i.val := by dsimp [z]; omega",
                  ind+f"simpa only [atRow] using page_sound {name} {decl} z c"]
    lines+=["end "+pfx,"#print axioms "+pfx+"."+name+"_verified"]
    (out/(name+".lean")).write_text("\n".join(lines)+"\n",encoding="utf-8")
    blocks.append({"module":name,"old_size":old,"mode":"anchor" if anchor else "terminal",
                   "rows":len(parents),"inputs":len(ws),"coordinate_charts":len(charts)})
for m,layer in anchors.items():
    size=int(m)
    for i0,a in layer.items():
        i=int(i0)
        word=roots[i][2]
        chart=a.get("predecessor")
        if chart is None:
            pre=["".join(map(str,[j%4,j//4])) for j in range(16)]
            s=list(range(3));h=list(range(4));charts=[]
        else:
            pid=chart["anchor"]
            pre=anchors[str(size-1)][str(pid)]["words"]
            s=chart["sites"]
            h=[chart["colours"].index(j) for j in range(4)]
            charts=[(size-1,size,pack(roots[pid][2]),pack(word),certificate(0,s[:-1],h))]
        audit={ (x,c):other for x,c,*other in a["rows"]}
        records=[]
        for x in pre:
            for c in range(4):
                result=audit[x,c]
                z=[0]*size
                for k in range(size-1):
                    z[s[k]]=h[int(x[k])]
                z[s[-1]]=c
                assert "".join(map(str,z))==result[0]
                records.append(0 if len(result)==1 else 1+certificate(*result[1:]))
        output("AnchorAtlas"+str(i),size,pack(word),True,list(map(pack,pre)),
               s,h,list(map(pack,a["words"])),records,charts)
for order,a in levels.items():
    m=int(order)-2
    classified=terms[order]["cases"]
    lookup={(r,y,c):(tag,i,p,h) for r,y,c,tag,i,p,h in classified}
    for rid0,plan in a["one_deletion"]["charts"].items():
        rid=int(rid0)
        aid=plan["anchor"]
        old=roots[aid][2]
        packed_parent=pack(grow(m,old,plan["spoke"]))
        h=[plan["h"][i] for i in range(4)] if "h" in plan else plan["palette"]
        inverse=[h.index(i) for i in range(4)]
        sites=plan["p"] if "p" in plan else plan["sites"]
        proofs=[(m+1,m+1,packed_parent,pack(roots[rid][2]),certificate(0,sites,inverse)),
                (m,m+1,pack(old),packed_parent,certificate(0,list(range(m)),list(range(4))))]
        ys=anchors[str(m)][str(aid)]["words"]
        records=[]
        for y in ys:
            for hue in range(4):
                tag,i,p,h=lookup[rid,y,hue]
                assert roots[i][0]==tag
                records.append(1+certificate(i,p,h))
        output("TerminalAtlas"+str(rid),m+1,packed_parent,False,list(map(pack,ys)),
               list(range(m+1)),list(range(4)),[],records,proofs)
assert sum(b["inputs"] for b in blocks)==(51380 if supplement else 23712)
assert len(blocks)==(380 if supplement else 237)
(out/"blocks.json").write_text(json.dumps(blocks,indent=2)+"\n")
