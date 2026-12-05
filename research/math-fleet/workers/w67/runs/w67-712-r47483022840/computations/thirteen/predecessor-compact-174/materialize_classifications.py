"""Materialize the exact pure-Lean classified predecessor rows from a corpus."""
import argparse, hashlib, io, json, re, tarfile
from pathlib import Path
from materialize_degree_frontier import split

def git(b):return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def require(ok,msg):
    if not ok:raise ValueError(msg)

def data(archive):
    with tarfile.open(fileobj=io.BytesIO(archive),mode="r:gz") as tar:
        return {s:tar.extractfile(s).read() for s in tar.getnames()}

def raw_rows(root,goal,selected):
    manifest=json.loads((root/"index.json").read_bytes())
    for r in manifest["single_cases"]:
        if r["goal"]!=goal or selected is not None and r["index"] not in selected:continue
        path=root/"single"/f"ThirteenE{goal}P{r['index']:04d}.tar.gz"
        content=path.read_bytes();require(git(content)==r["archive_git_blob"],"single row digest")
        yield r,content
    for p in manifest["packets"]:
        if p["goal"]!=goal or selected is not None and not selected.intersection(p["indices"]):continue
        buf=(root/"packets"/f"E{goal}-{p['indices'][0]:04d}.tar.gz").read_bytes()
        require(git(buf)==p["archive_git_blob"],"packet digest")
        items=data(buf);index=json.loads(items["index.json"])
        require(index["indices"]==p["indices"] and p["goal"]==index["goal"],"packet membership")
        for r in index["rows"]:
            if selected is not None and r["index"] not in selected:continue
            body=items[f"ThirteenE{goal}P{r['index']:04d}.tar.gz"]
            require(git(body)==r["archive_git_blob"],"member digest")
            yield r,body

def shape(name,goal,bitmap):
    opens=["open FleetHelpers.LinkCertificate FleetHelpers.CoreDegreeFrontier FleetHelpers.PairDegreeFrontier",
           "open FleetHelpers.PairClassificationCohort",
           "set_option maxRecDepth 24000","set_option maxHeartbeats 24000000","set_option Elab.async false",""]
    imports=["PairClassificationCohort",name]
    if bitmap:imports+=["TwelveDegreeBitmap","PairDegreeBitmap","TwelveTriangleTable"]
    lines=["import FleetHelpers."+x for x in imports]+["","namespace FleetHelpers."+name]+opens
    lines+=["def entry : Parent := ⟨baseMask,required,model.listed⟩","",
        "theorem parent_count : (present (triples 12).length baseMask).length + required = targetEdges := by",
        "  change (present 220 baseMask).length + required = targetEdges",
        "  decide +kernel",
        "private theorem old_rows : model.clauses = triangleClauses 12 baseMask := by"]
    if bitmap:lines+=["  rw [FleetHelpers.TriangleDictionary.Twelve.clauses_eq]"]
    lines+=["  decide +kernel","",
        "private theorem degree_rows : cuts = minimumCuts 12 baseMask required ++",
        "    pairCuts 12 baseMask targetEdges 102 := by"]
    if bitmap:
        lines+=["  have tab : FleetHelpers.DegreeBitmap.pack (FleetHelpers.DegreeStarTable.table 12) =",
                "      FleetHelpers.DegreeBitmap.Twelve.rows := by",
                "    rw [FleetHelpers.DegreeStarTable.Twelve.table_eq,FleetHelpers.DegreeBitmap.Twelve.pack_eq]",
                "  rw [FleetHelpers.DegreeBitmap.Twelve.minimumCuts_eq,",
                "    FleetHelpers.PairDegreeBitmap.pairCuts_eq FleetHelpers.DegreeBitmap.Twelve.rows tab",
                "      (by decide : (triples 12).length = 220)]"]
    lines+=["  decide +kernel","",
        f"theorem checked : Classified 12 {goal} 102 entry := by",
        "  refine ⟨parent_count,?_⟩","  intro m count legal one two",
        "  exact PairDegreeFrontier.classify model cuts 12 baseMask required targetEdges 102",
        "    (by decide +kernel) (by decide +kernel) old_rows degree_rows",
        "    (by change ∀ a ∈ model.listed, (present 66 a).length = required; decide +kernel)",
        "    reject m count legal one two",""]
    if goal==175:lines+=["theorem empty : entry.listed = [] := rfl",""]
    lines+=["#print axioms checked","end FleetHelpers."+name,""]
    return "\n".join(lines)

def group_sources(cases,goal,head,group_size):
    empty=goal==175
    groups=[];out={}
    def content(mod,imports,body):
        lines=["import FleetHelpers."+i for i in imports]
        if empty:lines+=["import FleetHelpers.PairClassificationTerminal"]
        lines+=["","namespace FleetHelpers."+mod,
            "open FleetHelpers.CoreDegreeFrontier FleetHelpers.LinkCertificate FleetHelpers.PairDegreeFrontier",
            "open FleetHelpers.PairClassificationCohort",""]+body+["","end FleetHelpers."+mod,""]
        out[mod]="\n".join(lines)
    for k in range(0,len(cases),group_size):
        names=cases[k:k+group_size];mod=head+"Group"+str(len(groups)).zfill(3);groups.append(mod)
        proof=f"(PairClassificationCohort.start 12 {goal} 102)";emp="PairClassificationTerminal.start"
        for n in reversed(names):
            proof=f"(PairClassificationCohort.cons {n}.checked {proof})"
            if empty:emp=f"(PairClassificationTerminal.cons {n}.empty {emp})"
        body=["def rows : List Parent := ["+",".join(n+".entry" for n in names)+"]","",
             f"theorem classified : AllClassified 12 {goal} 102 rows :=","  "+proof]
        if empty:body+=["","theorem terminal : PairClassificationTerminal.AllEmpty rows :=","  "+emp]
        content(mod,[n+"Shape" for n in names],body)
    def combine_groups(members):
        ids=members[-1]+".rows";pr=members[-1]+".classified";em=members[-1]+".terminal"
        for g in reversed(members[:-1]):
            ids=f"({g}.rows ++ {ids})";pr=f"(PairClassificationCohort.join {g}.classified {pr})"
            if empty:em=f"(PairClassificationTerminal.join {g}.terminal {em})"
        return ["def rows : List Parent := "+ids,"",f"theorem classified : AllClassified 12 {goal} 102 rows :=","  "+pr],em
    level=0
    while len(groups)>32:
        next_groups=[]
        for offset in range(0,len(groups),16):
            members=groups[offset:offset+16]
            mod=f"{head}Layer{level:02d}Group{len(next_groups):03d}"
            body,em=combine_groups(members)
            if empty:body+=["","theorem terminal : PairClassificationTerminal.AllEmpty rows :=","  "+em]
            content(mod,members,body)
            next_groups.append(mod)
        groups=next_groups;level+=1
    body,em=combine_groups(groups)
    if empty:
        body+=["","theorem terminal : PairClassificationTerminal.AllEmpty rows :=","  "+em,"",
               "theorem refute (b : Nat) (hb : b ∈ rows.map Parent.mask) (m want : Nat)",
               f"    (sum : (present (triples 12).length b).length + want = {goal})",
               "    (card : (present (pairs 12).length m).length = want) (safe : Legal 12 b m)",
               f"    (one : MeetsMinimum 12 b want m) (two : MeetsPairs 12 b {goal} 102 m) : False :=",
               "  PairClassificationTerminal.refute classified terminal b hb m want sum card safe one two",
               "","#print axioms refute"]
    else:body+=["","#print axioms classified"]
    content(head,groups,body);return out

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("corpus",type=Path);p.add_argument("output",type=Path)
    p.add_argument("goal",type=int,choices=[174,175]);p.add_argument("--index",action="append",type=int)
    p.add_argument("--complete",action="store_true");p.add_argument("--bitmap",action="store_true")
    p.add_argument("--dense",action="store_true",help="use each original single-file source")
    p.add_argument("--cohort");p.add_argument("--group-size",type=int,default=16)
    a=p.parse_args();selected=set(a.index) if a.index else None
    folder=a.output/"FleetHelpers";folder.mkdir(exist_ok=True,parents=True)
    ns=a.cohort or f"ThirteenE{a.goal}Classification"
    require(bool(re.fullmatch(r"[A-Z][A-Za-z0-9]*",ns)) and a.group_size>0,"bad module options")
    meta={};modules=0
    for r,b in raw_rows(a.corpus,a.goal,selected):
        i=r["index"];name=f"ThirteenE{a.goal}P{i:04d}";require(i not in meta,"duplicate case")
        fields=data(b);case=json.loads(fields["case.json"]);source=fields["FleetHelpers/"+name+".lean"]
        require(git(source)==case["lean_git_blob"] and git(fields["certificate.json"])==case["raw_git_blob"],"source integrity")
        raw=json.loads(fields["certificate.json"])
        require(raw["n"]==12 and raw["goal"]==a.goal and raw["pair_cap"]==102 and raw["base"]==r["base"],"wrong model")
        if a.dense: pieces={name:source.decode()}
        else:
            pieces=split(source.decode(),name);pieces.pop(name+"CoreShape")
        pieces[name+"Shape"]=shape(name,a.goal,a.bitmap)
        for mod,text in pieces.items():(folder/(mod+".lean")).write_text(text)
        meta[i]=name;modules+=len(pieces)
    require(meta and (selected is None or selected==set(meta)),"unavailable requested case")
    if a.complete:require(set(meta)==set(range(4881 if a.goal==175 else 0,4974)),"incomplete full roster")
    group=group_sources([meta[k] for k in sorted(meta)],a.goal,ns,a.group_size)
    for mod,text in group.items():(folder/(mod+".lean")).write_text(text)
    print(f"{len(meta)} parent classifications, {modules+len(group)} Lean modules")
if __name__=="__main__":main()
