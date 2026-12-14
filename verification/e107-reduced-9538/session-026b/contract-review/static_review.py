#!/usr/bin/env python3
"""Independent static contracts and dormant-gate checks. Does not execute Lean."""
import ast
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
# Keep the actual canonical spelling literal rather than deriving it from input.
ROOT = "OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2"
TARGET = "OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2"
GROUPS = [0, 163, 256, 366, 376, 434, 512, 657, 716, 768, 883]
FLAGS = ["--root=.", "-j1", "-M24000", "-DElab.async=false", "-DwarningAsError=true",
         "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "--json"]
NEW = ["E107Quadrant1Close8f15", "E107Quadrant2Assembly8f15", "E107Quadrant3Close5a57",
       "E107Quadrant4Close5a57", "E107RegisteredH2Assembly1754", "E107RegisteredH2Audit1754"]
EXPECTED = {
    "root-group-request.json": "043e701d92ac6a581a490a109c9cd52ee80713ac6fa9e46dbdecf2acf7745b7b",
    "root-group-check.py": "1a6e95cb8f0479f7ee8ccf664afb545a230d5e025df6afd10c4c8fa628e355c8",
    "root-group-workflow.yml": "39eafae286a6a86f3b1b1a3109d3b7f64d01881b41e2150daa08a7d5b80d3ba3",
    "root-group-bootstrap-runtime.py": "79a99a96210a417ca1bc1d29d4265a260be8a82a5c34a02a9f34e777464374c6",
    "root-group-emit-text-evidence.py": "9461462aa115c802a2df70b3d803a63e7846841d94c8ee6f2bfcfff8159db581",
    "OriginalRoot.lean": "e1ad997a5e1c281e0af7dec198350da35de60b5804e46e5f74320f94f5e0a1f2",
    "Q1OriginalQuadrant.lean": "4c340ec18eed26433b2c1cfd0bc637bac828cf9c5afe58f1b67f888e01236f47",
    "Q2OriginalQuadrant.lean": "515a5c39f306e3d02c6e28c15a724c78b9970126afb724c20f0b3b988e188386",
    "Q1Close.lean": "977dd68420b46911c091e7ca8e81ef7326b924dc442844e2ee52d385e19d712c",
    "Q2Assembly.lean": "ae876c9e365c1059090210fc699eb6f8bcf317b64fa43473024f61951117cc92",
    "RootAssembly.lean": "8a47765ac2e57e34b63373d4a27bcebb44e54b9cfda2256c1603c23d57d40e9b",
    "RootAudit.lean": "519a4211053032651dea7b5bd4448dbf5af9176460a857ae16c6ad25eb86de57",
    "source-graph.json": "273de9a92126654e53fd951f903850556ff82a5064974b7c02e983a3409fdb05",
}


def identity(raw):
    return dict(bytes=len(raw), sha256=hashlib.sha256(raw).hexdigest(),
                git_blob=hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest())


def main():
    checks = []
    def check(ok, label):
        checks.append(dict(check=label, pass_=bool(ok)))
        if not ok:
            raise AssertionError(label)
    files = {}
    for name, digest in EXPECTED.items():
        raw = (HERE / name).read_bytes()
        files[name] = identity(raw)
        check(files[name]["sha256"] == digest, "immutable bytes: " + name)
    request = json.loads((HERE / "root-group-request.json").read_bytes())
    graph = json.loads((HERE / "source-graph.json").read_bytes())
    q1 = json.loads((HERE / "q1-request.json").read_bytes())
    q2 = json.loads((HERE / "q2-request.json").read_bytes())
    root = (HERE / "OriginalRoot.lean").read_text()
    check("def H1 : Prop := ∀ i : Nat, i < 256 → E107Copy91.Refuted i" in root,
          "literal original semantic Root.H1")
    check("def H2 : Prop := ∀ i : Nat, 256 ≤ i → i < 512 → E107Copy91.Refuted i" in root,
          "literal original semantic Root.H2")
    for i, file in [(1, "Q1Close.lean"), (2, "Q2Assembly.lean")]:
        text = (HERE / file).read_text()
        check("theorem closed : " + ROOT + ".H" + str(i) + " :=" in text,
              "unconditional exact public Q" + str(i) + " conclusion")
        check(request["quadrants"][i-1]["source"]["sha256"] == files[file]["sha256"],
              "fresh root gate uses exact peer Q" + str(i) + " source")
    for k, lo, hi in [(1,0,163),(2,163,256)]:
        check(f"def H{k} : Prop := ∀ i : Nat, {lo} ≤ i → i < {hi} → RawRefuted i" in
              (HERE / "Q1OriginalQuadrant.lean").read_text(), "Q1 finite input " + str(k))
    for k, lo, hi in [(1,256,366),(2,366,376),(3,376,434),(4,434,512)]:
        check(f"def H{k} : Prop := ∀ i : Nat, {lo} ≤ i → i < {hi} → RawRefuted i" in
              (HERE / "Q2OriginalQuadrant.lean").read_text(), "Q2 finite input " + str(k))
    providers = {g["group"]: g for g in request["groups"]}
    check(list(providers) == GROUPS, "eleven exact ordered original groups")
    for group, quadrant, number in [(0,1,1),(163,1,2),(256,2,1),(366,2,2),(376,2,3),(434,2,4)]:
        spec = providers[group]["source"]
        raw = (HERE / (str(group) + "-source.lean")).read_bytes()
        check(all(identity(raw)[k] == spec[k] for k in identity(raw)), "finite group source pin " + str(group))
        check("theorem closed : " + ROOT + f"_H{quadrant}_R2.H{number} :=" in raw.decode(),
              "literal finite group conclusion " + str(group))
    for group in GROUPS:
        provider = providers[group]
        spec = provider["acceptance_report"]
        raw = (HERE / (str(group) + "-acceptance_report.json")).read_bytes()
        check(all(identity(raw)[k] == spec[k] for k in identity(raw)), "accepted report immutable identity " + str(group))
        accepted = json.loads(raw)
        check(accepted["complete"] is True and accepted["group" + str(group) + "_closed"] is True
              and accepted["artifact_sha256"] == provider["artifact"]["sha256"]
              and accepted["summary_sha256"] == provider["receipt"]["sha256"],
              "exact previously accepted original artifact " + str(group))
    check(q2["prerequisites"]["group366"]["acceptance"] is None and
          q2["prerequisites"]["group434"]["acceptance"] is None,
          "old disabled Q2 nulls distinguished from newly bound accepted inputs")
    check(providers[366]["artifact"]["run_id"] == 49229259493 and
          providers[434]["artifact"]["run_id"] == 49217935260, "Q2 uses current366 and accepted434")
    check(request["canonical_cohort"] == {"group":0,"stock_stage":"root"}, "single original canonical cohort")
    check(request["execution"]["new_module_order"] == NEW and
          request["execution"]["strict_compile_kernel_commands"] == 12 and
          request["execution"]["strict_compiler_flags"] == FLAGS == q1["execution"]["strict_compiler_flags"],
          "six fresh pairs retain complete strict compiler flags")
    rows = {r["module"]: r for r in graph["modules"]}
    check(len(rows) == len(graph["modules"]) == 75, "unique full75 module graph")
    reused = {r["module"] for g in request["groups"] for r in g["exports"]}
    check(len(reused)==69 and set(rows)==reused | set(NEW) and not reused & set(NEW),
          "69 reused plus six fresh graph exactly")
    reached=set(); todo=[NEW[-1]]
    while todo:
        name=todo.pop()
        if name in reached: continue
        reached.add(name)
        for dep in rows[name]["imports"]:
            if dep in rows: todo.append(dep)
            else: check(name in request["canonical"] and dep in graph["runtime_boundary"],
                        "trusted external import boundary " + name + ":" + dep)
    check(reached==set(rows), "full graph reachable from literal final audit")
    driver=(HERE/"root-group-check.py").read_text()
    tree=ast.parse(driver)
    # Execute only the frozen pure helper bodies, never main or a proof command.
    names={"need","identity","derive_request","audit_source","loader_parts"}
    selected=[n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name in names]
    env=dict(hashlib=hashlib,json=json,ROOT=ROOT,TARGET=TARGET)
    exec(compile(ast.Module(body=selected,type_ignores=[]),"frozen-pure-helpers","exec"),env)
    expected_names=[ROOT+".main","E107Quadrant1_8f15.closed","E107Quadrant2_8f15.closed",
                    "E107Quadrant3_5a57.closed","E107Quadrant4_5a57.closed","E107RegisteredH2_1754.closed"]
    names,audit=env["audit_source"](request)
    check(names==expected_names and audit==(HERE/"RootAudit.lean").read_bytes(),
          "six exact literal examples and ordered public axiom contracts")
    check(sum(l.startswith("example :") for l in audit.decode().splitlines())==6,
          "literal example count six")
    derived=env["derive_request"](request,"_run/runtime-setup/receipt.json",b'{}\n')
    original=json.loads(json.dumps(derived)); original["runtime_setup"]["report"]=None
    check(original==request and request["runtime_setup"]["report"] is None,
          "runtime derivation mutates exactly one new receipt field")
    for path in ["../receipt.json","_run/runtime-setup/other.json"]:
        try: env["derive_request"](request,path,b'{}\n')
        except ValueError: ok=True
        else: ok=False
        check(ok,"reject wrong dynamic receipt path "+path)
    base={"M.olean":{"bytes":10}}
    check(env["loader_parts"]("M",base)==base,"loader requires real primary")
    with_hash=dict(base,**{"M.olean.hash":{"bytes":16}})
    check(env["loader_parts"]("M",with_hash)==base,"known Lake hash metadata is not loaded code")
    for bad in [{}, {"M.olean.hash":{}}, dict(base,**{"M.ir":{}}),dict(base,**{"M.olean.extra":{}})]:
        try: env["loader_parts"]("M",bad)
        except ValueError: ok=True
        else: ok=False
        check(ok,"reject invalid native family "+repr(sorted(bad)))
    check("Missing genuine Lean search root" not in driver and
          'result["native_search_roots"]' in driver,
          "direct root gate avoids oldQ1 nonexistent search-directory guard")
    with tempfile.TemporaryDirectory(dir=HERE,prefix="disabled-independent-") as temp:
        dest=Path(temp)/"result"
        argv=[sys.executable,"-I",str(HERE/"root-group-check.py"),"--request",str(HERE/"root-group-request.json")]
        for opt in ["evidence","artifacts","formal","lean-bin"]: argv.extend(["--"+opt,str(Path(temp)/"absent")])
        argv.extend(["--output",str(dest)])
        proc=subprocess.run(argv,capture_output=True,timeout=20)
        disabled=json.loads((dest/"result.json").read_bytes())
        check(proc.returncode==2 and proc.stderr==b"" and disabled["status"]=="DISABLED_UNBOUND"
              and disabled["commands"]==[] and disabled["artifacts"]==[] and not disabled["complete"],
              "actual disabled request refuses before archives runtime and Lean")
        dormant=dict(argv=argv,exit_code=proc.returncode,stdout=proc.stdout.decode(),stderr=proc.stderr.decode())
    result=dict(schema="e107-q1-q2-independent-static-contract-review-v1",session="sess-20261214-0607-026b",
                reviewed_head="01717ce3",claim_commit="12e5ca0719dfd0591a065514600ff1fb68e837b0",
                status="STATIC_CONTRACT_REVIEW_PASS_NATIVE_PENDING",checks=checks,checks_passed=len(checks),
                immutable_inputs=files,disabled_guard=dormant,
                recommendation="Authenticate actual1754 root gate; exact freshQ1/Q2 are already included. Do not launch duplicate proof gates.",
                native_proof_accepted=False,lean_executed=False,remote_mutation=False,
                full_original_zip_bytes_authenticated_here=False,original_accepted_reports_rehashed=True,
                required_actual_evidence=["immutable executing workflow and enabled request", "same-run pinned runtime bootstrap",
                    "eleven original source-bound accepted ZIP identities and coherent loader families", "six strict compilations and six fresh exact kernel markers",
                    "six literal contracts with twelve positioned messages and six standard-only axiom reports"],
                acceptance_limits="Static source/contract review only. Actual root or Q1/Q2 acceptance requires independent terminal transcript authentication; full native payload authentication must be stated separately if binaries were not read.")
    output=HERE/"independent-static-review.json"
    with output.open("x") as stream: json.dump(result,stream,indent=2,sort_keys=True);stream.write("\n")
    print(json.dumps({"status":result["status"],"checks":len(checks),"receipt":identity(output.read_bytes())}))


if __name__=="__main__": main()
