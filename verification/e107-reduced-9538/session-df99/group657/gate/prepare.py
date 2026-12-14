"""Prepare the owned Group657 gate from the activated reviewed Group256 gate.

--review-worktree writes only explicitly unbound static-preflight material.
Only --source-commit produces request.json bound to an actual immutable commit.
Neither mode activates a workflow, mutates Git, or executes Lean.
"""
import argparse
import ast
import copy
import difflib
import hashlib
import json
from pathlib import Path
import re
import subprocess
import time

HERE = Path(__file__).resolve().parent
SESSION = "sess-20261214-0410-df99"
CLAIM = "6f2b26ae6b8ac036ea79c675fb952be67cda6e81"
ORIGINAL = "b6e1c930043bbd5dbd883a7db46735e5ce6b2135"
UPSTREAM = "da51d4458a976a62ad5e55c6beb445ecf0820e9d"
ROOT_SOURCE = "ae6d33ac2615c421cf86405e6ba7f2945247c779"
PREFIX = "verification/e107-reduced-9538/session-df99/group657/gate"
WORKFLOW = ".github/workflows/e107-packet-group657-df99.yml"
SOURCE_PREFIX = "lemmas/E107SessionDf99/PacketGroups/Group657/"
QUADRANT_PATH = "lemmas/E107Session8738/PacketGroups/Group512/Quadrant.lean"
LEAVES = ("23", "24", "25", "26")


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}


def save(path, value):
    path.write_text(json.dumps(value, indent=2)+"\n")


def promoted(raw):
    marker = b"/-\nCanonical certificate packaging"
    assert raw.count(marker) == 1
    return raw.replace(marker, b"/-!\nCanonical certificate packaging", 1)


def read_source(repo, source_commit, path, quadrant_commit=None):
    if source_commit:
        return git(repo, "show", source_commit+":"+path)
    if path.startswith(SOURCE_PREFIX):
        return (repo/path).read_bytes()
    if path == QUADRANT_PATH:
        assert quadrant_commit, "Actual immutable peer quadrant is required"
        return git(repo, "show", quadrant_commit+":"+path)
    return git(repo, "show", CLAIM+":"+path)


def build(repo, source_commit, quadrant_commit=None):
    baseline = json.loads((HERE/"baseline/request.json").read_text())
    claim = json.loads((HERE/"baseline/claim.json").read_text())
    rows = {row["id"]: row for row in claim["source_rows"]}
    prerequisites = claim["read_only_prerequisites"]
    assert prerequisites["third_quadrant"]["candidate_path"] == QUADRANT_PATH
    assert prerequisites["third_quadrant"]["owner"] == "sess-20261214-0409-8738"
    assert claim["owned_scope"]["theorem"] == "E107Group657Df99.closed"
    checks = []

    def require(condition, label):
        checks.append({"check": label, "passed": bool(condition)})
        assert condition, label

    def source(path):
        return read_source(repo, source_commit, path, quadrant_commit)

    def binding(path):
        raw = source(path)
        return {"source_path": path, **pin(raw),
                "imports": re.findall(r"^import ([A-Za-z0-9_.]+)\s*$", raw.decode(), re.M)}

    def original(row):
        raw = git(repo, "show", ORIGINAL+":"+row["source_path"])
        require(pin(raw) == {key: row[key] for key in pin(raw)}, row["id"]+" original immutable identity")
        return raw

    root = copy.deepcopy(baseline["stages"][0])
    require(binding(root["source_path"]) == {key: root[key] for key in binding(root["source_path"])}, "peer Root fixed identity and canonical imports")
    require(source(root["source_path"]) == git(repo, "show", ROOT_SOURCE+":"+root["source_path"]), "peer Root unchanged from ae6d33ac")

    def reduction(ident, row, path, bound=None):
        target_id = row["path"].removeprefix("reductions/").removesuffix(".lean")
        result = {"id": ident, "path": row["path"], **(binding(path) if bound is None else bound),
                  "module": row["module"], "hypothesis_count": row["hypothesis_count"],
                  "expected": {"type": "reduction", "problem": target_id,
                               "theorem": row["theorem"], "imports": row["parent_module"],
                               "target": row["target"], "verdict": "accepted",
                               "reason": "kernel accepted; axioms within propext, Classical.choice, Quot.sound",
                               "module": row["module"]}}
        require(result["imports"] == [row["parent_module"]], ident+" literal import")
        return result

    quadrant_pending = None if quadrant_commit else {"source_path":QUADRANT_PATH,"bytes":None,"sha256":None,"git_blob":None,"imports":[rows["reduction08"]["parent_module"]],"binding_status":"PENDING_IMMUTABLE_PEER_SOURCE"}
    quadrant = reduction("quadrant", rows["reduction08"], QUADRANT_PATH, quadrant_pending)
    if quadrant_commit:
        require(source(QUADRANT_PATH) == git(repo,"show",quadrant_commit+":"+QUADRANT_PATH), "peer third quadrant exact immutable source")
        require(source(QUADRANT_PATH) == promoted(original(rows["reduction08"])), "peer third quadrant exact original reduction08 plus one module-comment marker")
    inter_path = SOURCE_PREFIX+"Intermediate.lean"
    intermediate = reduction("intermediate", rows["reduction10"], inter_path)
    require(source(inter_path) == promoted(original(rows["reduction10"])), "owned Intermediate exact reduction10 plus one comment marker")
    stages = [root, quadrant, intermediate]
    wrappers = []
    for n in LEAVES:
        row = rows["leaf"+n]
        path = SOURCE_PREFIX+"Leaf"+n+".lean"
        raw = source(path)
        require(raw == promoted(original(row)), "leaf"+n+" entire original proof/data preserved except module-comment marker")
        require(raw.count(("theorem OMA.solution : "+row["target"]+" := by").encode()) == 1, "leaf"+n+" literal theorem target")
        leaf = {"id": "leaf"+n, "path": row["path"], **binding(path),
                "module": "E107Group657OriginalLeaf"+n+"_Df99", "hypothesis_count": 0,
                "expected": {"type": "step", "problem": row["path"].removeprefix("proofs/").removesuffix(".lean"),
                             "theorem": "OMA.solution", "imports": row["parent_module"],
                             "target": row["target"], "verdict": "accepted",
                             "reason": "kernel accepted; axioms within propext, Classical.choice, Quot.sound"}}
        require(leaf["imports"] == [intermediate["module"]], "leaf"+n+" original import graph")
        stages.append(leaf)
        namespace = "E107Group657Leaf"+n+"_Df99"
        wrapper_path = SOURCE_PREFIX+"Validation/Leaf"+n+".lean"
        wrapper_raw = source(wrapper_path).decode()
        require(wrapper_raw.count("namespace "+namespace+"\n") == 1, "wrapper"+n+" unique namespace")
        require(wrapper_raw.endswith("\nend "+namespace+"\n"), "wrapper"+n+" terminal namespace close")
        inverse = wrapper_raw.replace("namespace "+namespace+"\n\n", "", 1).removesuffix("\nend "+namespace+"\n")
        require(inverse == raw.decode(), "wrapper"+n+" exact namespace inverse")
        wrapper = {"id": "wrapper"+n, **binding(wrapper_path),
                   "module": "E107Group657ValidationLeaf"+n+"_Df99",
                   "theorem": namespace+".OMA.solution", "target": row["target"],
                   "namespace": namespace, "original_stock_stage": "leaf"+n}
        require(wrapper["imports"] == [intermediate["module"]], "wrapper"+n+" independent canonical import")
        wrappers.append(wrapper)

    close_path = SOURCE_PREFIX+"Validation/CloseGroup.lean"
    close = {"id": "close_group", **binding(close_path), "module": "E107Group657CloseDf99",
             "theorem": "E107Group657Df99.closed", "target": rows["reduction10"]["target"], "hypothesis_count": 0}
    require(close["imports"] == [row["module"] for row in wrappers], "closure imports precisely four namespace wrappers")
    close_text = source(close_path).decode()
    require(close_text.count("namespace E107Group657Df99") == 1, "closure exact namespace")
    match = re.search(r"theorem closed\s*:\s*(.*?)\s*:=\s*(.*?)\s*end E107Group657Df99\s*$", close_text, re.S)
    require(match is not None, "closure has one explicit unconditional theorem")
    require(" ".join(match.group(1).split()) == close["target"], "closure exact target without extra premise")
    require(" ".join(match.group(2).split()) == intermediate["expected"]["theorem"]+" "+" ".join(row["theorem"] for row in wrappers), "closure exact original reducer applied to original sibling solutions")
    validation = wrappers+[close]
    audits = []
    root_type = copy.deepcopy(baseline["audits"][0]["examples"][0])

    def exact_type(row):
        namespace = row["expected"]["theorem"].removesuffix(".main")
        return {"type": " → ".join([namespace+".H"+str(i) for i in range(1, row["hypothesis_count"]+1)]+[row["expected"]["target"]]), "term": row["expected"]["theorem"]}

    for row, n in zip(stages[3:], LEAVES):
        audits.append({"id": row["id"], "module": "E107Group657OriginalAudit"+n+"_Df99",
                       "imports": [row["module"]], "examples": [copy.deepcopy(root_type), exact_type(quadrant), exact_type(intermediate), {"type": row["expected"]["target"], "term": "OMA.solution"}],
                       "axiom_names": baseline["audits"][0]["axiom_names"][:5]+[quadrant["expected"]["theorem"], intermediate["expected"]["theorem"], "OMA.solution"]})
    audits.append({"id": "combined", "module": "E107Group657CombinedAuditDf99", "imports": [close["module"]],
                   "examples": [{"type": row["target"], "term": row["theorem"]} for row in validation],
                   "axiom_names": [row["theorem"] for row in validation]})
    request = {"schema": "e107-group657-stock-native-v1", "enabled": bool(source_commit and quadrant_commit), "session": SESSION, "claim_commit": CLAIM,
               "scope": "Exact original Group657 reduction10 and unconditional third-quadrant.H2 composition for cases [657,716), using separately owned compatible Root and peer third quadrant, with original leaves [657,671),[671,682),[682,702),[702,716). No larger quadrant, all990, registered H2/root or publication claim.",
               "upstream": copy.deepcopy(baseline["upstream"]), "runtime": copy.deepcopy(baseline["runtime"]), "canonical": copy.deepcopy(baseline["canonical"]),
               "stages": stages, "execution": copy.deepcopy(baseline["execution"]), "workflow_path": WORKFLOW,
               "provenance": {"source_commit": source_commit, "source_binding_status": "IMMUTABLE" if source_commit else "UNBOUND_WORKTREE_PREFLIGHT_ONLY", "original_packet_commit": ORIGINAL,
                              "baseline_gate": "Activated and independently reviewed Group256 four-leaf gate", "baseline_driver_sha256": pin((HERE/"baseline/check.py").read_bytes())["sha256"],
                              "root_compatibility": {"owner_session":"sess-20261214-0409-8f15","source_commit":ROOT_SOURCE,"source_path":root["source_path"],"identity":{key:root[key] for key in ("bytes","sha256","git_blob")},"acceptance_claimed_by_preparation":False},
                              "third_quadrant": {"owner_session":"sess-20261214-0409-8738","source_path":QUADRANT_PATH,"source_commit":quadrant_commit,"status":"IMMUTABLE_SOURCE_REVIEWED" if quadrant_commit else "PENDING_PEER_SOURCE","original_source":rows["reduction08"],"acceptance_claimed_by_preparation":False},
                              "read_only_prerequisites": [{key: row[key] for key in ("source_path", "bytes", "sha256", "git_blob")} for row in (root, quadrant)],
                              "original_sources": [{key: row[key] for key in ("id", "source_path", "path", "bytes", "sha256", "git_blob")} for row in rows.values()],
                              "original_source_repairs": "One module-comment ! inserted in each owned Intermediate and original leaf copy; all remaining source bytes preserved. Namespace wrappers have exact inverses; closure applies original main to four original solutions without extra premises.",
                              "authorship": "All W9061580/W9061629, b95b,92ea,a639,3823,7759,l8f5,n2xr,82f0 and original selection/classification/solver/resolution/certificate credits remain. Peer8f15 owns the compatible Root. df99 owns only Group657 source-header repairs, wrappers, exact composition and verification.",
                              "groups_closed_if_gate_passes": [657,716], "root_problem_proved": False},
               "validation_sources": validation, "audits": audits, "native_seed_stock_stage": "leaf26", "proof_source_cap_bytes": 524288}
    request["upstream"]["commit"] = UPSTREAM
    require(request["upstream"]["commit"] == UPSTREAM, "exact current upstream pin")
    require([row["hypothesis_count"] for row in stages] == [4,3,4,0,0,0,0], "literal root/quadrant/intermediate hypothesis inventory")
    require(len(stages) == 7 and len(stages+validation)+len(audits) == 17, "seven actual stock and seventeen native modules")
    require(sum(len(row["examples"]) for row in audits) == 21 and sum(len(row["axiom_names"]) for row in audits) == 37, "twenty-one exact types and thirty-seven named axiom reports")
    for row in stages+validation:
        if row["bytes"] is not None: require(row["bytes"] <= 524288, row["id"]+" unchanged source-size cap")
    return request, {"status": "PASS_EXACT_SOURCE_REVIEW" if quadrant_commit else "OWNED_SOURCES_PASS_PEER_QUADRANT_PENDING", "session": SESSION, "claim_commit": CLAIM,
                     "source_commit": source_commit, "checks": checks, "passed_checks": len(checks),
                     "quadrant_commit":quadrant_commit,"peer_quadrant_pending":quadrant_commit is None,
                     "source_bindings": [{"id": row["id"], **(quadrant_pending if row["id"]=="quadrant" and quadrant_pending else binding(row["source_path"]))} for row in stages+validation],
                     "lean_executed": False, "canonical_acceptance_claimed": False, "group657_proved": False}


def driver_and_workflow(request):
    before = (HERE/"baseline/check.py").read_text()
    replacements = [("Group256", "Group657"), ("group256", "group657"), ("sess-20261214-0409-8738", SESSION),
                    ("leaf06", "leaf23"), ("leaf07", "leaf24"), ("leaf08", "leaf25"), ("leaf09", "leaf26"),
                    ("wrapper06", "wrapper23"), ("wrapper07", "wrapper24"), ("wrapper08", "wrapper25"), ("wrapper09", "wrapper26"),
                    ("Leaf06", "Leaf23"), ("Leaf07", "Leaf24"), ("Leaf08", "Leaf25"), ("Leaf09", "Leaf26"),
                    ("_8738", "_Df99"), ("E107Group657CloseGroup8738", "E107Group657CloseDf99"), ("E107Group657_Df99.closed", "E107Group657Df99.closed"),
                    ("[4, 4, 4, 0, 0, 0, 0]", "[4, 3, 4, 0, 0, 0, 0]"), ("quadrant.H1 composition", "quadrant.H2 composition"), ("Only cases256 through365 close", "Only cases657 through715 close")]
    after = before
    for old, new in replacements:
        assert old in after, old
        after = after.replace(old, new)
    functions = [{node.name: ast.get_source_segment(text, node) for node in ast.walk(ast.parse(text)) if isinstance(node, ast.FunctionDef) and node.name != "main"} for text in (before,after)]
    assert functions[0] == functions[1] and len(functions[0]) == 17
    (HERE/"check.py").write_text(after)
    (HERE/"driver-adaptation.patch").write_text("".join(difflib.unified_diff(before.splitlines(True),after.splitlines(True),fromfile="baseline/check.py",tofile="check.py")))
    workflow = (HERE/"baseline/e107-packet-group256-8738.yml").read_text().replace("Group256","Group657").replace("group256","group657")
    workflow = workflow.replace("session-8738/group657/gate/rebound", "session-df99/group657/gate").replace("session-8738/group657/gate/", "session-df99/group657/gate/")
    workflow = workflow.replace("e107-packet-group657-8738", "e107-packet-group657-df99").replace("verification 8738", "verification df99")
    baseline_upstream = json.loads((HERE/"baseline/request.json").read_text())["upstream"]["commit"]
    workflow = workflow.replace("          ref: "+baseline_upstream, "          ref: "+UPSTREAM)
    start = workflow.index("    paths:\n"); end = workflow.index("permissions:\n",start)
    triggers = [PREFIX+"/check.py", PREFIX+"/request.json", WORKFLOW]+[row["source_path"] for row in request["stages"]+request["validation_sources"]]
    workflow = workflow[:start]+"    paths:\n"+"".join("      - '"+path+"'\n" for path in triggers)+workflow[end:]
    start = workflow.index("          sparse-checkout: |\n"); end = workflow.index("      - name: Preserve",start)
    sparse = [PREFIX+"/", request["stages"][0]["source_path"], request["stages"][1]["source_path"], SOURCE_PREFIX, WORKFLOW]
    workflow = workflow[:start]+"          sparse-checkout: |\n"+"".join("            /"+path+"\n" for path in sparse)+workflow[end:]
    (HERE/"e107-packet-group657-df99.yml").write_text(workflow)
    return {"unchanged_driver_helpers": sorted(functions[0]), "unchanged_driver_helper_count": 17, "scope_replacements": replacements}


def lint_preflight(repo, upstream_repo, request, name):
    assert request["provenance"]["third_quadrant"]["source_commit"], "Full actual seven-stage lint requires the committed peer quadrant"
    stage = HERE/"preflight"/name
    assert not stage.exists(), "Use a fresh lint output directory"
    stage.mkdir(parents=True)
    report = {"session": SESSION, "status": "running", "source_commit": request["provenance"]["source_commit"],
              "upstream_commit": UPSTREAM, "trusted_inputs": [], "stages": [], "lean_executed": False, "canonical_stock_acceptance_claimed": False}
    trusted = {row["path"]: row for row in request["upstream"]["trusted_files"]}
    paths = ["tools/lint.py","tools/large_proofs.txt","data/catalog.json","data/extra.json","data/extra2.json","data/extra3.json.gz","data/placeholders.json"]

    def stage_file(path, raw, row):
        identity = pin(raw)
        assert identity == {key: row[key] for key in identity}, path
        target = stage/path; target.parent.mkdir(parents=True,exist_ok=True); target.write_bytes(raw)
        return {"path": path, **identity}

    try:
        for path in paths:
            report["trusted_inputs"].append(stage_file(path,git(upstream_repo,"show",UPSTREAM+":"+path),trusted[path]))
        for row in request["canonical"]:
            assert git(upstream_repo,"rev-parse",UPSTREAM+":"+row["path"]).decode().strip() == row["git_blob"]
            report["trusted_inputs"].append(stage_file(row["path"],(HERE/"baseline/canonical"/(row["git_blob"]+".lean")).read_bytes(),row))
        for row in request["stages"]:
            commit = request["provenance"]["source_commit"]
            raw = read_source(repo,commit,row["source_path"],request["provenance"]["third_quadrant"]["source_commit"])
            source = stage_file(row["path"],raw,row)
            argv = ["python3","-I","tools/lint.py",row["path"],"data/catalog.json"]
            started=time.monotonic(); result=subprocess.run(argv,cwd=stage,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=150)
            record={"id":row["id"],"source":source,"source_path":row["source_path"],"argv":argv,"cwd":str(stage),"exit_code":result.returncode,"elapsed_seconds":round(time.monotonic()-started,6)}
            for stream,raw in (("stdout",result.stdout),("stderr",result.stderr)):
                filename=row["id"]+"."+stream;(stage/filename).write_bytes(raw);record[stream]=filename;record[stream+"_identity"]=pin(raw)
            record["verdict"]=verdict=json.loads(result.stdout)
            record["expected_fields_match"]=all(verdict.get(key)==row["expected"][key] for key in ("type","problem","theorem","imports","target"))
            if row["hypothesis_count"]:
                record["expected_fields_match"] &= len(verdict.get("hypotheses",[]))==row["hypothesis_count"] and verdict.get("module")==row["module"]
            record["passed"]=result.returncode==0 and verdict.get("ok") is True and verdict.get("errors")==[] and result.stderr==b"" and record["expected_fields_match"]
            report["stages"].append(record); save(stage/"audit.json",report)
            print(json.dumps({"stage":row["id"],"exit_code":result.returncode,"passed":record["passed"],"errors":verdict.get("errors")}),flush=True)
        assert all(pin((stage/row["path"]).read_bytes())=={key:row[key] for key in ("bytes","sha256","git_blob")} for row in report["trusted_inputs"])
        report["trusted_inputs_unchanged"]=True
        report["status"]="PASS_STATIC_LINT_ONLY" if all(row["passed"] for row in report["stages"]) else "FAIL_STATIC_LINT"
    except Exception as error:
        report["status"]="PREFLIGHT_INFRASTRUCTURE_FAILURE";report["failure"]=repr(error);raise
    finally:
        save(stage/"audit.json",report)
    assert report["status"]=="PASS_STATIC_LINT_ONLY"


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-repo",type=Path,required=True)
    parser.add_argument("--upstream-repo",type=Path,required=True)
    mode=parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--source-commit")
    mode.add_argument("--review-worktree",action="store_true")
    parser.add_argument("--quadrant-source-commit",help="Actual immutable peer-owned Group512 quadrant commit; omitted means binding remains explicitly pending")
    parser.add_argument("--run-lint",metavar="FRESH_OUTPUT_NAME")
    args=parser.parse_args()
    for baseline_row in json.loads((HERE/"baseline-provenance.json").read_text())["inputs"]:
        assert pin((HERE/baseline_row["prepared_path"]).read_bytes()) == {key:baseline_row[key] for key in ("bytes","sha256","git_blob")}
        assert git(args.source_repo,"rev-parse",baseline_row["source_commit"]+":"+baseline_row["source_path"]).decode().strip() == baseline_row["git_blob"]
    if args.source_commit:
        assert re.fullmatch(r"[0-9a-f]{40}",args.source_commit)
        assert git(args.source_repo,"rev-parse",args.source_commit+"^{commit}").decode().strip()==args.source_commit
        subprocess.run(["git","-C",str(args.source_repo),"merge-base","--is-ancestor",CLAIM,args.source_commit],check=True)
    if args.quadrant_source_commit:
        assert re.fullmatch(r"[0-9a-f]{40}",args.quadrant_source_commit)
        assert git(args.source_repo,"rev-parse",args.quadrant_source_commit+"^{commit}").decode().strip()==args.quadrant_source_commit
        if args.source_commit:subprocess.run(["git","-C",str(args.source_repo),"merge-base","--is-ancestor",args.quadrant_source_commit,args.source_commit],check=True)
    assert git(args.source_repo,"show",CLAIM+":verification/e107-reduced-9538/session-df99/group657/claim.json")== (HERE/"baseline/claim.json").read_bytes()
    request,review=build(args.source_repo,args.source_commit,args.quadrant_source_commit)
    assert git(args.upstream_repo,"rev-parse",UPSTREAM+":tools").decode().strip()==request["upstream"]["tools_tree"]
    for row in request["upstream"]["trusted_files"]+request["canonical"]:
        assert git(args.upstream_repo,"rev-parse",UPSTREAM+":"+row["path"]).decode().strip()==row["git_blob"],row["path"]
    baseline_upstream = json.loads((HERE/"baseline/request.json").read_text())["upstream"]["commit"]
    changed_inputs = git(args.upstream_repo,"diff","--name-status",baseline_upstream,UPSTREAM,"--","tools","data").decode().splitlines()
    assert not changed_inputs, "Current checker or catalog changed; independent review is required"
    save(HERE/"upstream-refresh.json",{"schema":"e107-group657-upstream-refresh-v1","previous_commit":baseline_upstream,"latest_observed_commit":UPSTREAM,"tools_tree":request["upstream"]["tools_tree"],"complete_tools_tree_identical":True,"trusted_file_count":len(request["upstream"]["trusted_files"]),"all_trusted_files_identical":True,"canonical_ancestor_count":len(request["canonical"]),"all_canonical_ancestors_identical":True,"changed_tools_data_paths":changed_inputs,"checker_and_limits_unchanged":True,"new_lean_execution":False})
    for row in request["stages"]:
        assert not git(args.upstream_repo,"ls-tree",UPSTREAM,"--",row["path"]).strip(),"Stock destination already exists: "+row["path"]
    adaptation=driver_and_workflow(request)
    ready = bool(args.source_commit and args.quadrant_source_commit)
    save(HERE/("request.json" if ready else "request.pending.json"),request)
    save(HERE/("source-review.json" if ready else "source-review.pending.json"),review)
    save(HERE/"preparation-review.json",{"status":"INERT_IMMUTABLE_PREPARATION" if ready else "SOURCE_OR_PEER_QUADRANT_BINDING_PENDING","source_commit":args.source_commit,"quadrant_source_commit":args.quadrant_source_commit,"claim_commit":CLAIM,**adaptation,"stock_stages":7,"native_compiler_kernel_pairs":17,"literal_type_examples":21,"named_axiom_reports":37,"raw_commands":41,"workflow_activated":False,"lean_executed":False,"group657_proved":False})
    if args.run_lint:
        assert Path(args.run_lint).name==args.run_lint
        lint_preflight(args.source_repo,args.upstream_repo,request,args.run_lint)
    print(json.dumps({"source_commit":args.source_commit,"quadrant_source_commit":args.quadrant_source_commit,"source_checks":review["passed_checks"],"source_binding":"IMMUTABLE" if ready else "PENDING","workflow_activated":False}))


if __name__ == "__main__":
    main()
