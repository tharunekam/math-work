"""Materialize isolated Lean leaf modules, exact shape checks and cohort membership.

Each input is a produce_degree_frontier.py tar.gz. The original packed Lean
and JSON hashes are validated before splitting. Inputs must describe distinct
13-vertex representatives of the 174 -> 221 problem.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import tarfile

CORE_SHAPE = "import FleetHelpers.CoreDegreeFrontier\nimport FleetHelpers.FourteenPilot\n\nnamespace FleetHelpers.FourteenPilot\n\nopen FleetHelpers.LinkCertificate FleetHelpers.CoreDegreeFrontier\nset_option maxRecDepth 24000\nset_option maxHeartbeats 16000000\nset_option Elab.async false\n\n/-- The old bit mask has 174 registered triples. -/\ntheorem core_base_card : (present (triples oldVertices).length baseMask).length = 174 := by\n  decide +kernel\n\nprivate theorem model_size : model.size = (pairs oldVertices).length := by decide +kernel\nprivate theorem model_budget : model.budget + required = model.size := by decide +kernel\nprivate theorem old_clauses : model.clauses = triangleClauses oldVertices baseMask := by\n  decide +kernel\nprivate theorem vertex_cuts : cuts = minimumCuts oldVertices baseMask required := by\n  decide +kernel\n\n/-- This actual 13-vertex deletion representative cannot be extended to 221\ntriples on 14 vertices while satisfying the necessary maximum-deletion degrees. -/\ntheorem actual_core_case (m : Nat) (count : (present (pairs oldVertices).length m).length = required)\n    (legal : Legal oldVertices baseMask m)\n    (degrees : MeetsMinimum oldVertices baseMask required m) : False :=\n  blocks model cuts oldVertices baseMask required model_size model_budget old_clauses rfl\n    vertex_cuts reject m count legal degrees\n\n#print axioms actual_core_case\nend FleetHelpers.FourteenPilot\n"

def git(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()

def split(source, name):
    namespace="namespace FleetHelpers."+name
    start=source.index(namespace)
    decl=source.index("def oldVertices")
    first=source.index("private theorem v")
    tail=source.index("\ntheorem reject ")
    head=source[start:decl]
    end="end FleetHelpers."+name+"\n"
    data=source[:first].replace("private def ","def ").rstrip()+"\n\n"+end
    lines=source[first:tail].strip().splitlines()
    leaf_ids=[]
    branches=[]
    rows={}
    width=max(2,len(str(len(lines)-1)))
    for line in lines:
        m=re.fullmatch(r"private theorem v(\d+) : check cx\1 t\1 = true := (.+)",line)
        if not m: raise ValueError(f"unexpected validation declaration {line[:50]}")
        if m[2]=="by decide +kernel":
            leaf_ids.append(int(m[1]))
            local=name+"Leaf"+m[1].zfill(width)
            rows[local]="import FleetHelpers."+name+"Data\n\n"+head+line.removeprefix("private ")+"\n"+end
        elif m[2].startswith("Bool.and_eq_true_iff.mpr "):
            branches.append(line)
        else: raise ValueError(f"unexpected branch validation {m[2]}")
    if len(leaf_ids)*2-1!=len(lines): raise ValueError("not a full binary split tree")
    imports="".join("import FleetHelpers."+leaf+"\n" for leaf in rows)
    rows[name+"Data"]=data
    rows[name]=imports+"\n"+head+"\n".join(branches)+"\n"+source[tail:]
    rows[name+"CoreShape"]=CORE_SHAPE.replace("FourteenPilot",name)
    return rows

def receive(path,reuse_pilot=False):
    with tarfile.open(path,"r:gz") as t:
        record=json.load(t.extractfile("case.json"))
        name="FourteenCase"+str(record["index"]).zfill(3)
        raw=t.extractfile("certificate.json").read()
        source=t.extractfile("FleetHelpers/"+name+".lean").read()
    for k,body in [("raw",raw),("lean",source)]:
        if git(body)!=record[k+"_git_blob"] or hashlib.sha256(body).hexdigest()!=record[k+"_sha256"]:
            raise ValueError("source digest mismatch in "+str(path))
    c=json.loads(raw)
    if (c["n"],c["old_count"],c["goal"],c["need"],c["base"])!=(13,174,221,47,record["base"]):
        raise ValueError("wrong row parameters")
    if reuse_pilot and record["raw_git_blob"]=="51df36beb012f6f9abdd9ab76e664bb603ea3c26":
        alias=f"""import FleetHelpers.FourteenPilotCoreShape

namespace FleetHelpers.{name}
open FleetHelpers.LinkCertificate FleetHelpers.CoreDegreeFrontier

theorem actual_core_case (m : Nat)
    (count : (present (pairs 13).length m).length = 47)
    (legal : Legal 13 {record['base']} m)
    (degrees : MeetsMinimum 13 {record['base']} 47 m) : False :=
  FourteenPilot.actual_core_case m count legal degrees

end FleetHelpers.{name}
"""
        return name,record,{name+"CoreShape":alias}
    return name,record,split(source.decode(),name)

def cohort(rows,name,group_size=8):
    if not re.fullmatch(r"[A-Z][A-Za-z0-9]*",name): raise ValueError("invalid Lean module")
    if not rows or group_size<1: raise ValueError("empty cohort or invalid group size")
    rows=sorted(rows,key=lambda r:r[1]["index"])
    if len({r["base"] for _,r in rows})!=len(rows) or len({r["index"] for _,r in rows})!=len(rows):
        raise ValueError("duplicate case")
    # The primary and supplemental source frontiers have distinct provenance.
    # The optional expected roster binds their exact union, including labels.
    result={}
    groups=[]
    pred=["    (count : (present (pairs 13).length m).length = 47)",
          "    (legal : Legal 13 b m) (degrees : MeetsMinimum 13 b 47 m) : False := by"]
    for start in range(0,len(rows),group_size):
        members=rows[start:start+group_size]
        mod=name+"Group"+str(len(groups)).zfill(3)
        groups.append(mod)
        lines=["import FleetHelpers.CoreDegreeCohort"]+["import FleetHelpers."+n+"CoreShape" for n,_ in members]
        chain="(no_rows 13 47)"
        for n,_ in reversed(members):
            chain="(add_row "+n+".actual_core_case "+chain+")"
        lines+=["","namespace FleetHelpers."+mod,
                "open FleetHelpers.LinkCertificate FleetHelpers.CoreDegreeFrontier FleetHelpers.CoreDegreeCohort","",
                "def bases : List Nat := ["+",".join(r["base"] for _,r in members)+"]","",
                "theorem all_blocked : AllBlocked 13 47 bases :=", "  "+chain,"",
                "theorem refute (b m : Nat) (hb : b ∈ bases)"]+pred+[
                "  exact all_blocked b hb m count legal degrees","","end FleetHelpers."+mod,""]
        result[mod]="\n".join(lines)
    names=groups[-1]+".bases"
    chain=groups[-1]+".all_blocked"
    for g in reversed(groups[:-1]):
        names="("+g+".bases ++ "+names+")"
        chain="(append_rows "+g+".all_blocked "+chain+")"
    lines=["import FleetHelpers."+g for g in groups]
    lines+=["","namespace FleetHelpers."+name,
            "open FleetHelpers.LinkCertificate FleetHelpers.CoreDegreeFrontier FleetHelpers.CoreDegreeCohort","",
            "def bases : List Nat := "+names,"",
            "theorem all_blocked : AllBlocked 13 47 bases :=","  "+chain,"",
            "theorem refute (b m : Nat) (hb : b ∈ bases)"]+pred+[
            "  exact all_blocked b hb m count legal degrees","",
            "#print axioms refute","end FleetHelpers."+name,""]
    result[name]="\n".join(lines)
    return result

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("output",type=Path)
    p.add_argument("archives",nargs="+",type=Path)
    p.add_argument("--cohort",default="Fourteen174Frontier")
    p.add_argument("--expected-roster",type=Path,help="JSON list of masks or objects with mask, ordered by global witness index")
    p.add_argument("--reuse-pilot",action="store_true",help="import the independently compiled FourteenPilotCoreShape when its exact witness matches")
    p.add_argument("--bitmap",action="store_true",help="use the kernel-verified shared 13-vertex incidence bitmap table for exact mask-degree comparisons")
    arg=p.parse_args()
    folder=arg.output/"FleetHelpers"
    folder.mkdir(exist_ok=True,parents=True)
    cases=[]
    files={}
    for tar in arg.archives:
        name,row,pieces=receive(tar,arg.reuse_pilot)
        if arg.bitmap:
            key=name+"CoreShape"
            old="""private theorem vertex_cuts : cuts = minimumCuts oldVertices baseMask required := by
  decide +kernel"""
            new="""private theorem vertex_cuts : cuts = minimumCuts oldVertices baseMask required := by
  change cuts = minimumCuts 13 baseMask required
  rw [FleetHelpers.DegreeBitmap.Thirteen.minimumCuts_eq]
  decide +kernel"""
            if old in pieces[key]:
                pieces[key]="import FleetHelpers.ThirteenDegreeBitmap\n"+pieces[key].replace(old,new)
            elif "FourteenPilotCoreShape" not in pieces[key]:
                raise ValueError("expected degree-table declaration missing")
        cases.append((name,row))
        if files.keys() & pieces.keys(): raise ValueError("duplicate module")
        files.update(pieces)
    if arg.expected_roster:
        source=json.loads(arg.expected_roster.read_bytes())
        expected={i:str(row["mask"] if isinstance(row,dict) else row) for i,row in enumerate(source)}
        actual={r["index"]:r["base"] for _,r in cases}
        if actual!=expected: raise ValueError("archive union disagrees with expected exact labeled roster")
    files.update(cohort(cases,arg.cohort))
    for mod,source in files.items():
        (folder/(mod+".lean")).write_text(source)
    print(f"{len(cases)} cases, {len(files)} Lean modules")
