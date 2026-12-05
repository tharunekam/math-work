"""Bind native positive-word rows, registered predecessor masks, and terminal labels."""
import argparse
import gzip
import hashlib
import itertools
import json
from pathlib import Path

PINS={"native.txt":"f5e08c85697be5f82cf867a77c0e66c370926f6a","mixed.json":"4e677573ae2c98f083d3791280ca7a915accee6a",
 "native-trace.txt":"9156fde9047c23e40215aae53ecaf0512e7c4647","mixed-trace.txt":"a48f788d91208af3190b8e71f352fe7391bb2781",
 "parents.gz":"a130e4c2d3ad8a460bc8e7f9000e299c83ea7cb4"}
TRACE="NativeMapsN13E174L1G0000"
GOAL="ThirteenE174Classification"

def blob(b):return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def require(x,s):
    if not x:raise ValueError(s)
def chain(xs,fn):
    v=xs[-1]
    for x in reversed(xs[:-1]):v=fn(x,v)
    return v
def a(xs):return chain(xs,lambda x,y:f"({x} ++ {y})")
def join(t,xs):return chain(xs,lambda x,y:f"({t} {x} {y})")
def lit(xs):return "["+",".join(map(str,xs))+"]"
def chunks(xs,k):return [xs[i:i+k] for i in range(0,len(xs),k)]
def module(dest,name,imports,body,ns=None):
    (dest/(name+".lean")).write_text("".join("import FleetHelpers."+x+"\n" for x in imports)+"\nnamespace FleetHelpers."+(ns or name)+
       "\nset_option maxRecDepth 24000\nset_option maxHeartbeats 32000000\nset_option Elab.async false\n\n"+body+"\n\nend FleetHelpers."+(ns or name)+"\n")

def generate(folder,dest):
    raw={nm:(folder/nm).read_bytes() for nm in PINS}
    require(all(blob(raw[nm])==oid for nm,oid in PINS.items()),"Unexpected input digest")
    canonical=[int(v[::-1],2) for v in raw["native.txt"].decode().splitlines()]
    mixed=[int(v["mask"]) for v in json.loads(raw["mixed.json"])]
    require(len(set(canonical))==len(canonical)==len(set(mixed))==len(mixed)==138,"Unexpected roster")
    par=json.loads(gzip.decompress(raw["parents.gz"]))
    parents=[int(v[::-1],2) for e in (134,135,136) for v in par[f"s12e{e}"]]
    old_trace=raw["native-trace.txt"].decode().splitlines();new_trace=raw["mixed-trace.txt"].decode().splitlines()
    require(len(old_trace)==len(new_trace)==1036,"Incomplete positive trace")
    triples=list(itertools.combinations(range(13),3));rank={e:i for i,e in enumerate(triples)}
    align={};records={};grouped={}
    for ix,(x,y) in enumerate(zip(old_trace,new_trace)):
        sid,l,origin,w=x.split();sid2,ll,local,z=y.split()
        require((sid,l)==(sid2,ll),"Transition order differs")
        sid,origin,local=int(sid),int(origin),int(local);link=int(l[::-1],2)
        require((sid,link) not in records,"Duplicate native link")
        records[sid,link]=ix;grouped.setdefault(sid,[]).append((link,ix))
        wo=[int(v,16) for v in w];wz=[int(v,16) for v in z]
        require(sorted(wo)==sorted(wz)==list(range(13)),"Invalid source permutation")
        if origin in align:
            require(align[origin][0]==local,"Conflicting mixed-class index")
            continue
        perm=[wz[wo.index(i)] for i in range(13)]
        remap=sum(1<<rank[tuple(sorted(perm[v] for v in e))] for i,e in enumerate(triples) if canonical[origin]>>i&1)
        require(remap==mixed[local],"Canonical-to-mixed transport failed")
        align[origin]=local,sum(v<<(4*i) for i,v in enumerate(perm))
    require(set(align)==set(range(138)) and len({x[0] for x in align.values()})==138,"Incomplete label alignment")
    defs=[]
    for key,vals in [("native",canonical),("mixed",mixed)]:
        gs=chunks(vals,8)
        defs += [f"def {key}{j:02d} : List Nat := {lit(xs)}" for j,xs in enumerate(gs)]
        defs += [f"def {key} : List Nat := "+a([f"{key}{j:02d}" for j in range(len(gs))])]
    module(dest,"PredecessorRosters13",[],"\n\n".join(defs))
    binding=[]
    for j,indices in enumerate(chunks(list(range(138)),8)):
        name=f"ThirteenRosterAlignment{j:02d}";binding.append(name);b=["open FleetHelpers.RosterAlignment FleetHelpers.PredecessorRosters13",""]
        for i in indices:
            idx,word=align[i];origin=canonical[i];target=mixed[idx];equal=origin==target
            b += [f"theorem r{i} : Related 12 mixed {origin} :=",
                  f"  ⟨{idx},{target},{word},by decide +kernel,"+("Or.inl rfl" if equal else "Or.inr (by decide +kernel)")+"⟩",""]
        acc="(RosterAlignment.nil 12 mixed)"
        for i in reversed(indices):acc=f"(RosterAlignment.cons r{i} {acc})"
        b+=[f"theorem checked : Aligned 12 native{j:02d} mixed :=","  "+acc]
        module(dest,name,["PredecessorRosters13","RosterAlignment"],"\n".join(b))
    module(dest,"ThirteenRosterAlignment",binding,"open FleetHelpers.RosterAlignment FleetHelpers.PredecessorRosters13\n\n"+
        "theorem checked : Aligned 12 PredecessorRosters13.native mixed :=\n  "+join("RosterAlignment.join",[m+".checked" for m in binding])+
        "\n\n#print axioms checked")
    module(dest,"ThirteenTerminalRoster",["PredecessorRosters13","Fourteen174Frontier"],
        "theorem mixed_eq_terminal : PredecessorRosters13.mixed = Fourteen174Frontier.bases := rfl")
    posmods={}
    for sid,xs in sorted(grouped.items()):
        xs=sorted(xs);blocks=chunks(xs,16);name=f"ThirteenPositiveLookup{sid:04d}";posmods[sid]=name
        b=["open FleetHelpers.PositiveLinks FleetHelpers.PredecessorRosters13",""]
        for k,records in enumerate(blocks):
            links=[x for x,i in records];idx=[i for x,i in records]
            b += [f"def links{k} : List Nat := {lit(links)}",f"def indices{k} : List Nat := {lit(idx)}",
                f"theorem hit{k} : ∀ a ∈ links{k}, ∃ r ∈ {TRACE}.rows, r.base = {parents[sid]} ∧ r.link = a ∧",
                "    PredecessorRosters13.native[r.childId]? = some r.target :=",
                f"  lookup_sound {parents[sid]} PredecessorRosters13.native {TRACE}.rows links{k} indices{k} (by decide +kernel)",""]
        b+=[f"def links : List Nat := "+a([f"links{k}" for k in range(len(blocks))]),
            f"theorem supported : ∀ a ∈ links, ∃ r ∈ {TRACE}.rows, r.base = {parents[sid]} ∧ r.link = a ∧",
            "    PredecessorRosters13.native[r.childId]? = some r.target := by","  intro a ha"]
        for k in range(len(blocks)-1):
            b+=["  rcases List.mem_append.mp ha with part | ha",f"  · exact hit{k} a part"]
        b+=[f"  exact hit{len(blocks)-1} a ha"]
        module(dest,name,["PredecessorRosters13","PositiveLinks",TRACE],"\n".join(b))
    bundles=[]
    groups=chunks(list(range(4974)),16)
    for j,nums in enumerate(chunks(list(range(len(groups))),16)):
        name=f"ThirteenPositiveRows{j:02d}";bundles.append(name)
        head=f"{GOAL}Layer00Group{j:03d}"
        imp=[head,"PositiveLinks","PredecessorRosters13",TRACE]+[posmods[k] for g in nums for k in groups[g] if k in posmods]
        lines=["open FleetHelpers.PositiveLinks FleetHelpers.PredecessorRosters13",""]
        for g in nums:
            parts=groups[g];ans=f"(PositiveLinks.nil PredecessorRosters13.native {TRACE}.rows)"
            for k in reversed(parts):
                p=f"ThirteenE174P{k:04d}"
                pr=f"{posmods[k]}.supported" if k in posmods else f"(PositiveLinks.empty (p := {p}.entry) rfl)"
                ans=f"(PositiveLinks.cons {pr} {ans})"
            lines+=[f"theorem g{g} : Supports {GOAL}Group{g:03d}.rows PredecessorRosters13.native {TRACE}.rows :=",
                "  "+ans,""]
        lines+=[f"theorem checked : Supports {head}.rows PredecessorRosters13.native {TRACE}.rows :=",
                "  "+join("PositiveLinks.join",[f"g{g}" for g in nums])]
        module(dest,name,imp,"\n".join(lines))
    module(dest,"ThirteenPositiveRows",[GOAL]+bundles,"open FleetHelpers.PositiveLinks\n\n"+
       f"theorem checked : Supports {GOAL}.rows PredecessorRosters13.native {TRACE}.rows :=\n  "+
       join("PositiveLinks.join",[m+".checked" for m in bundles])+"\n\n#print axioms checked")
    print(json.dumps(dict(classes=138,different=sum(canonical[i]!=mixed[j] for i,(j,w) in align.items()),fixed_indices=sum(i==j for i,(j,w) in align.items()),registered_links=sum(map(len,grouped.values())),positive_parents=len(grouped),modules=len(list(dest.glob('*.lean'))))))

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("inputs",type=Path);p.add_argument("output",type=Path)
    a0=p.parse_args();d=a0.output/"FleetHelpers";d.mkdir(parents=True,exist_ok=True);generate(a0.inputs,d)
