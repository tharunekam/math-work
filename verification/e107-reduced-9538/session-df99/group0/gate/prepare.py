"""Prepare an inert Group0 gate from the frozen Group163 gate and actual sources.
No Lean, Git mutation, workflow dispatch, or remote write is performed.
"""
import argparse, ast, copy, difflib, hashlib, json, re, subprocess
from pathlib import Path

HERE=Path(__file__).resolve().parent
SESSION="sess-20261214-0410-df99"
PREFIX="verification/e107-reduced-9538/session-df99/group0/gate"
WORKFLOW=".github/workflows/e107-packet-group0-df99.yml"
CLAIM="2f16ff57179cc4f3942875baa7c34ff22c31b334"
BASE_REF="d252379ebff1716ac1892f8e50be7b4edaac92e8"

def git(repo,*args):
    return subprocess.check_output(["git","-C",str(repo),*args])
def pin(b):
    return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def save(path,x):
    path.write_text(json.dumps(x,indent=2)+"\n")

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--source-repo",type=Path,required=True)
    ap.add_argument("--source-commit",required=True)
    ap.add_argument("--upstream-repo",type=Path)
    ap.add_argument("--upstream-commit")
    ap.add_argument("--root-source-path",help="Optional separately claimed compatible Root source; its full immutable bytes replace only the Root source binding")
    ap.add_argument("--root-owner-session")
    ap.add_argument("--root-claim-commit")
    a=ap.parse_args()
    assert re.fullmatch(r"[0-9a-f]{40}",a.source_commit),"Full immutable source commit required"
    assert git(a.source_repo,"rev-parse",a.source_commit+"^{commit}").decode().strip()==a.source_commit
    root_args=(a.root_source_path,a.root_owner_session,a.root_claim_commit)
    assert all(root_args) or not any(root_args),"Root path, owner and claim commit must be supplied together"
    if a.root_source_path:
        assert a.root_source_path.startswith("lemmas/") and a.root_source_path.endswith(".lean")
        assert ".." not in Path(a.root_source_path).parts and not Path(a.root_source_path).is_absolute()
        assert re.fullmatch(r"[0-9a-f]{40}",a.root_claim_commit),"Full immutable Root claim commit required"
        assert git(a.source_repo,"rev-parse",a.root_claim_commit+"^{commit}").decode().strip()==a.root_claim_commit
        subprocess.run(["git","-C",str(a.source_repo),"merge-base","--is-ancestor",a.root_claim_commit,a.source_commit],check=True)
        root_claim_ledger=git(a.source_repo,"show",a.root_claim_commit+":SWARM_STATE.md").decode()
        assert a.root_source_path in root_claim_ledger and a.root_owner_session in root_claim_ledger,"Root claim provenance absent"
    baseline=json.loads((HERE/"baseline/request.json").read_text())
    upstream=copy.deepcopy(baseline["upstream"])
    canonical=copy.deepcopy(baseline["canonical"])
    upstream_review={"requested_current_commit":a.upstream_commit,"comparison_complete":False,"inputs_match":False,"status":"historical pin retained pending current comparison"}
    if a.upstream_commit:
        assert a.upstream_repo is not None
        observed=[]
        old_inputs={r["path"]:r for r in upstream["trusted_files"]}
        current_tools=git(a.upstream_repo,"ls-tree","-r","--name-only",a.upstream_commit,"tools").decode().splitlines()
        paths=current_tools+[p for p in old_inputs if not p.startswith("tools/")]
        changed=[]
        for path in paths:
            raw=git(a.upstream_repo,"show",a.upstream_commit+":"+path)
            got=pin(raw)
            old=old_inputs.get(path)
            if old is None or old["git_blob"]!=got["git_blob"]:
                changed.append({"path":path,"before_git_blob":old["git_blob"] if old else None,"after_git_blob":got["git_blob"]})
            observed.append({"path":path,**got})
        upstream["trusted_files"]=observed
        for row in canonical:
            # Connector-fetched historical payloads are usable only when the
            # current immutable Git tree names the exact same authenticated blob.
            tree_blob=git(a.upstream_repo,"rev-parse",a.upstream_commit+":"+row["path"]).decode().strip()
            assert tree_blob==row["git_blob"],row["path"]
            cached=HERE/"baseline/canonical"/(tree_blob+".lean")
            raw=cached.read_bytes() if cached.is_file() else git(a.upstream_repo,"show",a.upstream_commit+":"+row["path"])
            got=pin(raw)
            assert got["git_blob"]==row["git_blob"] and got["bytes"]==row["bytes"],row["path"]
            if "sha256" in row:assert got["sha256"]==row["sha256"],row["path"]
        tree=git(a.upstream_repo,"rev-parse",a.upstream_commit+":tools").decode().strip()
        upstream["tools_tree"]=tree
        upstream["commit"]=a.upstream_commit
        upstream_review={"requested_current_commit":a.upstream_commit,"comparison_complete":True,"inputs_match":not changed,"status":"current trusted checker/catalog files pinned exactly; six canonical ancestors unchanged", "tools_tree":tree,"changed_inputs":changed,"verified_inputs":observed,"canonical_ancestors_unchanged":True,"checker_delta":"current-checker-delta.patch"}
    def source(path,frozen=False):
        data=git(a.source_repo,"show",a.source_commit+":"+path)
        if frozen:assert data==git(a.source_repo,"show",BASE_REF+":"+path),path
        return data
    def source_row(path,frozen=False):
        b=source(path,frozen)
        return {"source_path":path,**pin(b),"imports":re.findall(r"^import ([A-Za-z0-9_.]+)\s*$",b.decode(),re.M)}
    root,quadrant=copy.deepcopy(baseline["stages"][:2])
    for row in (root,quadrant):
        assert pin(source(row["source_path"],True))=={k:row[k] for k in ("bytes","sha256","git_blob")}
    original_root={k:root[k] for k in ("source_path","bytes","sha256","git_blob","imports")}
    original_root["source_reference"]=BASE_REF
    root_provenance={"mode":"unchanged_original","original_source":original_root,"acceptance_claimed_by_preparation":False}
    if a.root_source_path:
        original_imports=copy.deepcopy(root["imports"])
        candidate=source_row(a.root_source_path)
        assert candidate["source_path"]!=original_root["source_path"],"Original Root must remain unchanged"
        assert candidate["imports"]==original_imports,"Root canonical imports changed"
        root.update(candidate)
        root_provenance={"mode":"separately_owned_compatibility_compaction","owner_session":a.root_owner_session,"claim_commit":a.root_claim_commit,"source_commit":a.source_commit,"candidate_source":candidate,"original_source":original_root,"acceptance_claimed_by_preparation":False,"acceptance_requirement":"Root is the first genuine stock stage; downstream stages run only after unchanged current stock acceptance. The exact conditional type, standard-only axioms and fresh native kernel object are independently checked."}
    inter_path="lemmas/E107SessionDf99/PacketGroups/Group0/Intermediate.lean"
    inter_module=quadrant["module"]+"_H1_R1"
    inter_ns=inter_module.replace("OMAReductions.R_","OMA.R_",1)
    inter_id=quadrant["expected"]["problem"]+".H1.R1"
    inter_target=quadrant["expected"]["theorem"].removesuffix(".main")+".H1"
    inter={"id":"intermediate","path":"reductions/"+inter_id+".lean",**source_row(inter_path),"module":inter_module,"hypothesis_count":3,
      "expected":{"type":"reduction","problem":inter_id,"theorem":inter_ns+".main","imports":quadrant["module"],"target":inter_target,"verdict":"accepted","reason":"kernel accepted; axioms within propext, Classical.choice, Quot.sound","module":inter_module}}
    assert inter["imports"]==[quadrant["module"]]
    stages=[root,quadrant,inter]
    wrappers=[]
    for k,n in enumerate(["00","01","02"],1):
        original="lemmas/E107Session82f0/PacketGroups/Group0/Leaf"+n+".lean"
        wrapper="lemmas/E107Session82f0/PacketGroups/Group0/Validation/Leaf"+n+".lean"
        target=inter_ns+".H"+str(k)
        stages.append({"id":"leaf"+n,"path":"proofs/"+inter_id+".H"+str(k)+".lean",**source_row(original,True),"module":"E107Group0OriginalLeaf"+n+"_82f0","hypothesis_count":0,
          "expected":{"type":"step","problem":inter_id+".H"+str(k),"theorem":"OMA.solution","imports":inter_module,"target":target,"verdict":"accepted","reason":"kernel accepted; axioms within propext, Classical.choice, Quot.sound"}})
        ns="E107Group0Leaf"+n+"_82f0"
        wrappers.append({"id":"wrapper"+n,**source_row(wrapper,True),"module":"E107Group0ValidationLeaf"+n+"_82f0","theorem":ns+".OMA.solution","target":target,"namespace":ns,"original_stock_stage":"leaf"+n})
        original_text=source(original,True).decode();wrapper_text=source(wrapper,True).decode()
        assert "theorem OMA.solution : "+target+" := by" in original_text
        assert wrapper_text.replace("namespace "+ns+"\n\n", "",1).removesuffix("\nend "+ns+"\n")==original_text or wrapper_text.replace("namespace "+ns+"\n", "",1).replace("end "+ns+"\n", "",1).strip()==original_text.strip(), "wrapper inverse needs review"
    close_path="lemmas/E107SessionDf99/PacketGroups/Group0/Validation/CloseGroup.lean"
    close={"id":"close_group",**source_row(close_path),"module":"E107Group0CloseDf99","theorem":"E107Group0Df99.closed","target":inter_target,"hypothesis_count":0}
    assert close["imports"]==[r["module"] for r in wrappers]
    validation=wrappers+[close]
    audits=[]
    root_type=copy.deepcopy(baseline["audits"][0]["examples"][0])
    quadrant_type=copy.deepcopy(baseline["audits"][0]["examples"][1])
    inter_type={"type":" → ".join([inter_ns+".H"+str(k) for k in (1,2,3)]+[inter_target]),"term":inter_ns+".main"}
    root_axioms=baseline["audits"][0]["axiom_names"][:6]
    for row,n in zip(stages[3:],["00","01","02"]):
        audits.append({"id":"leaf"+n,"module":"E107Group0OriginalAudit"+n+"_Df99","imports":[row["module"]],"examples":[copy.deepcopy(root_type),copy.deepcopy(quadrant_type),copy.deepcopy(inter_type),{"type":row["expected"]["target"],"term":"OMA.solution"}],"axiom_names":root_axioms+[inter_ns+".main","OMA.solution"]})
    audits.append({"id":"combined","module":"E107Group0CombinedAuditDf99","imports":[close["module"]],"examples":[{"type":r["target"],"term":r["theorem"]} for r in validation],"axiom_names":[r["theorem"] for r in validation]})
    request={"schema":"e107-group0-stock-native-v1","enabled":True,"session":SESSION,"claim_commit":CLAIM,
      "scope":"Exact original Group0 reducer01 and unconditional composition for cases [0,163), using "+("the separately owned compatible Root prerequisite" if a.root_source_path else "the unchanged original Root prerequisite")+", unchanged quadrant, and original leaves [0,101),[101,133),[133,163). Other groups, all990, registered H2/root, and publication remain outside scope.",
      "upstream":upstream,"runtime":copy.deepcopy(baseline["runtime"]),"canonical":canonical,"stages":stages,"execution":copy.deepcopy(baseline["execution"]),"workflow_path":WORKFLOW,
      "provenance":{"source_commit":a.source_commit,"frozen_source_reference":BASE_REF,"original_packet_commit":"b6e1c930043bbd5dbd883a7db46735e5ce6b2135","baseline_gate":"Group163 at "+BASE_REF,"baseline_driver_sha256":hashlib.sha256((HERE/"baseline/check.py").read_bytes()).hexdigest(),"authorship":"W9061580/W9061629, n2xr, 7759, l8f5, 82f0 and all original geometric, selection, classification, solver, resolution and semantic-bridge authors retain credit. df99 only completes reducer-header repair, Group0 composition and verification."+(" The compatible Root prerequisite is separately owned by "+a.root_owner_session+"; df99 does not edit or claim authorship of it." if a.root_source_path else ""),"root_compatibility":root_provenance,"read_only_prerequisites":[{k:r[k] for k in ("source_path","bytes","git_blob","sha256")} for r in [root,quadrant]+stages[3:]+wrappers],"original_reducer_repair":"One module-comment ! inserted; all other original reduction01 bytes preserved.","groups_closed_if_gate_passes":[0,163],"root_problem_proved":False},
      "validation_sources":validation,"audits":audits,"native_seed_stock_stage":"leaf02","proof_source_cap_bytes":524288}
    for row in stages:
        assert row["bytes"]<=524288
        if a.upstream_commit:
            result=subprocess.run(["git","-C",str(a.upstream_repo),"cat-file","-e",a.upstream_commit+":"+row["path"]],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
            assert result.returncode!=0,"Stock destination already exists: "+row["path"]
    # Preserve complete original driver machinery; only exact scope labels differ.
    before=(HERE/"baseline/check.py").read_text();after=before
    replacements=[("E107 Group163","E107 Group0"),("e107-group163","e107-group0"),("group163_closed","group0_closed"),("Group163","Group0"),("sess-20261211-2255-82f0",SESSION),("leaf03","leaf00"),("leaf04","leaf01"),("leaf05","leaf02"),("wrapper03","wrapper00"),("wrapper04","wrapper01"),("wrapper05","wrapper02"),("Leaf03_82f0","Leaf00_82f0"),("Leaf04_82f0","Leaf01_82f0"),("Leaf05_82f0","Leaf02_82f0"),("E107Group0CloseGroup82f0","E107Group0CloseDf99"),("E107Group0_82f0.closed","E107Group0Df99.closed"),("quadrant.H2 composition","quadrant.H1 composition"),("Only cases163 through255 close","Only cases0 through162 close")]
    for x,y in replacements:after=after.replace(x,y)
    if a.root_source_path:
        after=after.replace("Six original stock stages", "Six genuine stock stages", 1)
    (HERE/"check.py").write_text(after)
    (HERE/"driver-adaptation.patch").write_text("".join(difflib.unified_diff(before.splitlines(True),after.splitlines(True),fromfile="baseline/check.py",tofile="check.py")))
    trees=[ast.parse(s) for s in (before,after)]
    funcs=[{n.name:ast.get_source_segment(s,n) for n in ast.walk(t) if isinstance(n,ast.FunctionDef) and n.name!="main"} for t,s in zip(trees,(before,after))]
    assert funcs[0]==funcs[1],"Driver helper changed"
    workflow=(HERE/"baseline/e107-packet-group163-82f0.yml").read_text()
    workflow=workflow.replace("Group163","Group0").replace("group163","group0")
    workflow=workflow.replace("session-82f0/canonical-packet/group0/gate","session-df99/group0/gate").replace("e107-packet-group0-82f0","e107-packet-group0-df99")
    workflow=workflow.replace("verification 82f0","verification df99")
    workflow=workflow.replace("          ref: e1153699066dbbc514af8075a7af96bf1d6ac733", "          ref: "+upstream["commit"])
    # Replace only trigger source list and sparse driver checkout routes.
    start=workflow.index("    paths:\n");end=workflow.index("permissions:\n",start)
    trigger=[PREFIX+"/check.py",PREFIX+"/request.json",WORKFLOW]+[r["source_path"] for r in stages+validation]
    workflow=workflow[:start]+"    paths:\n"+"".join("      - '"+p+"'\n" for p in trigger)+workflow[end:]
    start=workflow.index("          sparse-checkout: |\n");end=workflow.index("      - name: Preserve",start)
    sparse=[PREFIX+"/",root["source_path"],quadrant["source_path"],"lemmas/E107Session82f0/PacketGroups/Group0/","lemmas/E107SessionDf99/PacketGroups/Group0/",WORKFLOW]
    workflow=workflow[:start]+"          sparse-checkout: |\n"+"".join("            /"+p+"\n" for p in sparse)+workflow[end:]
    (HERE/"e107-packet-group0-df99.yml").write_text(workflow)
    save(HERE/"request.json",request)
    save(HERE/"upstream-comparison.json",upstream_review)
    review={"status":"INERT_PREPARATION_ONLY","source_commit":a.source_commit,"claim_commit":CLAIM,"root_compatibility":root_provenance,"unchanged_driver_helper_count":len(funcs[0]),"unchanged_driver_helpers":sorted(funcs[0]),"stages":[r["id"] for r in stages],"native_modules":14,"stock_checks":6,"literal_type_examples":16,"named_axiom_reports":28,"raw_commands":34,"source_bindings":[{"id":r["id"],**source_row(r["source_path"])} for r in stages+validation],"upstream_current_inputs_compared":upstream_review["comparison_complete"],"new_lean_execution":False,"workflow_activated":False,"source_files_modified":False,"group0_proved":False}
    save(HERE/"preparation-review.json",review)
    print(json.dumps({"status":review["status"],"source_commit":a.source_commit,"unchanged_helpers":len(funcs[0]),"sources":len(stages+validation),"upstream_current_inputs_compared":upstream_review["comparison_complete"]}))

if __name__=="__main__":main()
