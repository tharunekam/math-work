"""Emit the common order-12 masks and modular proofs of inclusion in both LP cohorts."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path


def blob(b):
    return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()


def app(xs):
    acc=xs[-1]
    for x in reversed(xs[:-1]):
        acc=f"({x} ++ {acc})"
    return acc


def chunks(xs,w):
    return [xs[i:i+w] for i in range(0,len(xs),w)]


def module(folder,name,imports,ns,body):
    header="".join("import FleetHelpers."+i+"\n" for i in imports)
    text=header+"\nnamespace FleetHelpers."+ns+"\n\n"+body+"\n\nend FleetHelpers."+ns+"\n"
    (folder/(name+".lean")).write_text(text)


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("parents",type=Path);p.add_argument("out",type=Path)
    a=p.parse_args();raw=a.parents.read_bytes()
    if blob(raw)!="a130e4c2d3ad8a460bc8e7f9000e299c83ea7cb4":raise ValueError("Wrong parent census")
    data=json.loads(gzip.decompress(raw));levels={}
    for s,want in [(134,4881),(135,89),(136,4)]:
        rows=data[f"s12e{s}"]
        if len(rows)!=want or any(len(x)!=220 or x.count("1")!=s or set(x)-set("01") for x in rows):
            raise ValueError("Invalid order-12 level")
        levels[s]=[int(x[::-1],2) for x in rows]
    allm=levels[134]+levels[135]+levels[136]
    if len(set(allm))!=4974:raise ValueError("Duplicate canonical mask")
    folder=a.out/"FleetHelpers";folder.mkdir(parents=True,exist_ok=True)
    ns="PredecessorRosters12"
    groups=chunks(allm,16);hi=chunks(allm[4881:],16);layers=chunks(list(range(len(groups))),16)
    def block(i):return f"b{i:03d}"
    def layer(i):return f"layer{i:02d}"
    def hi_block(i):return f"highBlock{i}"
    def literal(name,xs):return "def "+name+" : List Nat := [\n  "+",\n  ".join(map(str,xs))+"]"
    source_chunks=[]
    for j,ids in enumerate(layers):
        name=f"{ns}Data{j:02d}";source_chunks.append(name)
        body=[literal(block(i),groups[i]) for i in ids]
        if j==len(layers)-1:
            body.append("def tail : List Nat := "+app([block(i) for i in ids[1:]]))
            body.append("def "+layer(j)+" : List Nat := "+block(ids[0])+" ++ tail")
            body += [literal(hi_block(i),g) for i,g in enumerate(hi)]
        else:
            body.append("def "+layer(j)+" : List Nat := "+app([block(i) for i in ids]))
        module(folder,name,[],ns,"\n\n".join(body))
    middle=["def all12 : List Nat := "+app([layer(j) for j in range(len(layers))]),
            "def upper12 : List Nat := "+app([hi_block(j) for j in range(len(hi))]),
            "def r134 : List Nat := all12.take 4881","def r135 : List Nat := upper12.take 89",
            "def r136 : List Nat := upper12.drop 89",
            "theorem upper_in_all {b : Nat} (hb : b ∈ upper12) : b ∈ all12 := by",
            "  have overlap : ∀ t ∈ upper12, t ∈ tail := by decide +kernel",
            "  have hl : b ∈ layer19 := List.mem_append.mpr (Or.inr (overlap b hb))"]
    mem="hl"
    for _ in range(19):mem=f"(List.mem_append.mpr (Or.inr {mem}))"
    middle.extend(["  exact "+mem,"","theorem lengths : r134.length = 4881 ∧ r135.length = 89 ∧ r136.length = 4 := by",
                   "  decide +kernel"])
    module(folder,ns,source_chunks,ns,"set_option maxRecDepth 24000\nset_option maxHeartbeats 8000000\n\n"+"\n".join(middle))
    for goal in (174,175):
        head=f"ThirteenE{goal}Classification";out=f"Predecessor{goal}MaskInclusion"
        bundles=[]
        scope=layers if goal==174 else [list(range(len(hi)))]
        for j,ids in enumerate(scope):
            mod=f"{out}Block{j:02d}";bundles.append(mod);target=f"{head}Layer00Group{j:03d}"
            pri=[f"{head}Group{i:03d}" for i in ids]
            imports=([target] if goal==174 else [head])+[source_chunks[j] if goal==174 else source_chunks[-1]]
            body=["open FleetHelpers.PairClassificationCohort FleetHelpers.PredecessorRosters12",""]
            for i,g in zip(ids,pri):
                literal_name=block(i) if goal==174 else hi_block(i)
                body+=[f"theorem masks{i:03d} : {g}.rows.map Parent.mask = {literal_name} := rfl",""]
            if goal==174:
                defs=[target+".rows",layer(j)]
                if j==len(layers)-1:defs.append("tail")
                defs+=["List.map_append"]+[f"masks{i:03d}" for i in ids]
                body+=[f"theorem joined{j:02d} : {target}.rows.map Parent.mask = {layer(j)} := by",
                       "  simp only ["+",".join(defs)+"]"]
            module(folder,mod,imports,out,"\n".join(body))
        target="all12" if goal==174 else "upper12";members=([f"joined{j:02d}" for j in range(len(layers))] if goal==174 else [f"masks{i:03d}" for i in range(len(hi))])
        body=["open FleetHelpers.PairClassificationCohort FleetHelpers.PredecessorRosters12","",
              f"theorem masks : {head}.rows.map Parent.mask = {target} := by",
              f"  simp only [{head}.rows,{target},List.map_append,"+",".join(members)+"]",""]
        for s in ((134,135,136) if goal==174 else (135,136)):
            upper="all12" if s==134 else "upper12"
            # A bounded lookup in the level projection supplies membership in its source roster.
            which="take" if s in (134,135) else "drop"
            anchor="hb" if upper==target else "upper_in_all hb"
            body+=[f"theorem included{s} (i b : Nat) (h : r{s}[i]? = some b) :",
                   f"    b ∈ {head}.rows.map Parent.mask := by",
                   f"  have hpart : b ∈ r{s} := List.mem_of_getElem? h",
                   f"  have hcat : b ∈ {upper}.take {4881 if s==134 else 89} ++ {upper}.drop {4881 if s==134 else 89} :=",
                   "    List.mem_append.mpr (Or."+("inl" if which=="take" else "inr")+" hpart)",
                   f"  have hb : b ∈ {upper} := by simpa only [List.take_append_drop] using hcat",
                   "  rw [masks]","  exact "+anchor,""]
        module(folder,out,[ns,head]+bundles,out,"\n".join(body))
    print(f"{len(groups)} exact parent blocks, {len(hi)} upper blocks, {len(list(folder.glob('*.lean')))} sources")


if __name__=="__main__":
    main()
