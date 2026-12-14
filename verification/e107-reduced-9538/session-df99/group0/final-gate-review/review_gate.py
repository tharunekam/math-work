#!/usr/bin/env python3
"""Read-only independent review of the final Group0 gate; never execute Lean or activate CI."""
import ast
import copy
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

import yaml

BASE = Path(__file__).resolve().parent
WORKSPACE = BASE.parent.parent
GATE = WORKSPACE / "audit/group0-gate-df99"
OLD = GATE / "history/pre-root-compaction"
OUT = BASE / "final-gate-review"
UPSTREAM_REPO = WORKSPACE / "open-math-agents"
WORK_REPO = WORKSPACE / "e107"
PREVIOUS_UPSTREAM = "9c31fa9240be259eb46ebd66c2505f6af880de44"
UPSTREAM = "b91f71606d8d9939e7af985a31ccbe36a5a54818"
SOURCE = "ae6d33ac2615c421cf86405e6ba7f2945247c779"
ROOT_CLAIM = "1325e4fc33c20f01bfadf284f5ed6b719915321f"
PINNED = {
    "check.py": "96b36bd55fd15e7e69f80b8d179c83a7362345a6c5fe49186549ddb7081c2f99",
    "request.json": "80dffce6dd3b3cc6dabf0a21cc3f8b0b2711c4d8f82524c059ac3f32a2d768d2",
    "e107-packet-group0-df99.yml": "5d36b0fbe4eec62bda95c49e8908e2fccd3306abbabb501f10df6c2fa3c33c81",
}


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def pin(row):
    return {k: row[k] for k in ("bytes", "sha256", "git_blob")}


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args],
                                   env=dict(os.environ, GIT_NO_LAZY_FETCH="1"))


def save(path, value):
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n")


def differences(a, b, path=""):
    if isinstance(a, dict) and isinstance(b, dict):
        result = []
        for key in sorted(a.keys() | b.keys()):
            child = path + "/" + key
            if key not in a or key not in b:
                result.append(child)
            else:
                result.extend(differences(a[key], b[key], child))
        return result
    if isinstance(a, list) and isinstance(b, list) and len(a) == len(b):
        return [p for i, (x, y) in enumerate(zip(a, b)) for p in differences(x, y, path + "/" + str(i))]
    return [] if a == b else [path]


def main():
    OUT.mkdir(exist_ok=True)
    checks = []
    report = {"schema": "group0-independent-final-gate-review-v1",
              "reviewer_session": "sess-20261214-0410-df99",
              "review_scope": "Final Root prerequisite binding and exact Group0 gate preservation",
              "started_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
              "upstream_commit": UPSTREAM, "peer_source_commit": SOURCE,
              "lean_executed": False, "workflow_activated": False,
              "canonical_acceptance_claimed": False, "group0_closed": False,
              "checks": checks}

    def check(label, passed, detail=None):
        checks.append({"check": label, "passed": bool(passed), "detail": detail})
        if not passed:
            raise AssertionError(label)

    try:
        gate_bytes = {name: (GATE / name).read_bytes() for name in PINNED}
        report["gate_manifest"] = {name: identity(raw) for name, raw in gate_bytes.items()}
        report["baseline_manifest"] = {name: identity((OLD / name).read_bytes()) for name in PINNED}
        for name, raw in gate_bytes.items():
            check("frozen final artifact SHA256: " + name, identity(raw)["sha256"] == PINNED[name])
        old = json.loads((OLD / "request.json").read_bytes())
        request = json.loads(gate_bytes["request.json"])
        source_review = json.loads((BASE / "peer-ae6d33ac/report.json").read_bytes())
        check("prior independent actual source review passed",
              source_review["status"] == "STATIC_TRANSFORMATION_AND_CURRENT_LINT_PASS_NATIVE_GATE_PENDING"
              and source_review["passed_checks"] == 323 and source_review["failed_checks"] == 0)
        check("gate uses immutable peer source", request["provenance"]["source_commit"] == SOURCE == source_review["candidate_commit"])
        check("gate uses latest observed immutable upstream", request["upstream"]["commit"] == UPSTREAM)
        allowed_delta = {"/scope", "/upstream/commit", "/provenance/authorship", "/provenance/source_commit",
                         "/provenance/root_compatibility"}
        allowed_delta |= {prefix + key for prefix in ("/stages/0/", "/provenance/read_only_prerequisites/0/")
                          for key in ("source_path", "bytes", "sha256", "git_blob")}
        delta = differences(old, request)
        check("request changes confined to documented Root binding and provenance", set(delta) == allowed_delta, delta)
        report["changed_request_fields"] = delta
        root = request["stages"][0]
        check("peer Root exact source path", root["source_path"] == "lemmas/E107Session8f15/Root.lean")
        check("peer Root identity matches independent executed review", pin(root) == source_review["candidate"])
        compatibility = request["provenance"]["root_compatibility"]
        check("peer Root ownership preserved", compatibility["owner_session"] == "sess-20261214-0409-8f15"
              and compatibility["claim_commit"] == ROOT_CLAIM and compatibility["source_commit"] == SOURCE)
        check("preparation makes no canonical acceptance claim", compatibility["acceptance_claimed_by_preparation"] is False)
        check("Root claim precedes candidate source", subprocess.run(
            ["git", "-C", str(WORK_REPO), "merge-base", "--is-ancestor", ROOT_CLAIM, SOURCE],
            capture_output=True).returncode == 0)
        for key in ("module", "imports", "hypothesis_count", "path", "expected"):
            check("Root original contract unchanged: " + key, root[key] == old["stages"][0][key])
        check("all five other stock stage contracts unchanged", request["stages"][1:] == old["stages"][1:])
        check("all four native validation contracts unchanged", request["validation_sources"] == old["validation_sources"])
        check("all exact type/axiom audits unchanged", request["audits"] == old["audits"])
        for key in ("runtime", "canonical", "execution", "native_seed_stock_stage", "proof_source_cap_bytes"):
            check("preserved critical manifest section: " + key, request[key] == old[key])
        check("all 103 trusted input identities unchanged", request["upstream"]["trusted_files"] == old["upstream"]["trusted_files"]
              and len(request["upstream"]["trusted_files"]) == 103)
        check("complete tools tree unchanged", request["upstream"]["tools_tree"] == old["upstream"]["tools_tree"]
              == git(UPSTREAM_REPO, "rev-parse", UPSTREAM + ":tools").decode().strip())
        check("latest trusted tools/data git diff empty", git(UPSTREAM_REPO, "diff", PREVIOUS_UPSTREAM, UPSTREAM, "--", "tools", "data") == b"")
        trusted = request["upstream"]["trusted_files"] + request["canonical"]
        for row in trusted:
            raw = git(UPSTREAM_REPO, "show", UPSTREAM + ":" + row["path"])
            check("latest immutable trusted input authenticated: " + row["path"], identity(raw) == pin(row))
        sources = request["stages"] + request["validation_sources"]
        for row in sources:
            raw = git(WORK_REPO, "show", SOURCE + ":" + row["source_path"])
            check("immutable candidate authenticated: " + row["id"], identity(raw) == pin(row))
            check("candidate within original source cap: " + row["id"], len(raw) <= request["proof_source_cap_bytes"] == 524288)
        check("six stock stages retain exact order and hypotheses", [r["id"] for r in request["stages"]]
              == ["root", "quadrant", "intermediate", "leaf00", "leaf01", "leaf02"]
              and [r["hypothesis_count"] for r in request["stages"]] == [4, 2, 3, 0, 0, 0])
        counts = {"stock_stages": len(request["stages"]), "native_compiler_kernel_pairs": len(sources) + len(request["audits"]),
                  "exact_type_examples": sum(len(r["examples"]) for r in request["audits"]),
                  "ordered_axiom_reports": sum(len(r["axiom_names"]) for r in request["audits"])}
        counts["raw_commands"] = counts["stock_stages"] + 2 * counts["native_compiler_kernel_pairs"]
        check("complete six/14/16/28/34 inventory", list(counts.values()) == [6, 14, 16, 28, 34], counts)
        report["required_run_counts"] = counts
        old_driver = (OLD / "check.py").read_text()
        driver = gate_bytes["check.py"].decode()
        check("driver raw delta is only module-docstring wording", driver == old_driver.replace("Six original stock stages", "Six genuine stock stages", 1))
        before_ast, after_ast = ast.parse(old_driver), ast.parse(driver)
        before_ast.body = before_ast.body[1:]
        after_ast.body = after_ast.body[1:]
        check("all executable driver AST is unchanged", ast.dump(before_ast) == ast.dump(after_ast))
        helpers = [n for n in ast.walk(after_ast) if isinstance(n, ast.FunctionDef) and n.name != "main"]
        check("all 17 helper ASTs retained", len(helpers) == 17)
        report["unchanged_helpers"] = [n.name for n in helpers]
        constants = {node.targets[0].id: ast.literal_eval(node.value) for node in after_ast.body
                     if isinstance(node, ast.Assign) and isinstance(node.targets[0], ast.Name)
                     and node.targets[0].id in ("ALLOWED", "STRICT_FLAGS")}
        check("only standard axioms allowed", constants["ALLOWED"] == {"propext", "Classical.choice", "Quot.sound"})
        check("strict native flags unchanged and complete", constants["STRICT_FLAGS"] == request["execution"]["strict_compiler_flags"]
              == ["--root=.", "-j1", "-M24000", "-DElab.async=false", "-DwarningAsError=true", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "--json"])
        control_fragments = {
            "actual hosted checkout and committed executing inputs": ['head == os.environ.get("GITHUB_SHA")', '"Uncommitted executing harness input: "'],
            "unmodified actual stock commands": ['["bash", "tools/check.sh", row["path"], str(verdict_path)]', 'need(record["exit_code"] == 0'],
            "guard nonce and final theorem axiom authentication": ['"OMA guard: ok" in log and len(markers) == 1', 'reports[0].start() > log.index(markers[0])', 'need(set(used) <= ALLOWED'],
            "fresh native objects and genuine canonical-only seed": ['need(not build.exists()', 'for row in canonical:', '"Stock ancestor objects changed before native seeding"', '"Canonical native object copy differs from untouched stock object"', '"Preexisting new native object"'],
            "separate independent kernel process": ['[str(checker), "-v", module], build, env, 1800', 'out.read_text().strip() == "replaying " + module', '"Native object changed during kernel replay"'],
            "exact ordered axiom source positions": ['item.get("pos", {}).get("line") == expected_positions[name]', '[r["name"] for r in reports] == audit_names'],
            "strict source byte identity and untouched imports": ['"Strict source is not byte-identical"', '"Native import changed during replay"'],
            "full inventory required before closure": ['len(summary["commands"]) == 34', 'len(summary["native"]) == 14', 'sum(len(a["examples"]) for a in audits) == 16', 'for a in audits) == 28'],
            "raw failures persist and process fails": ['finally:\n        save()', 'return 0 if summary["complete"] else 1', 'summary["failure"] = str(error)'],
        }
        for label, fragments in control_fragments.items():
            check(label, all(f in driver for f in fragments))
        trusted_by_path = {r["path"]: r for r in trusted}
        for row in source_review["trusted_linter_inputs"]:
            check("executed linter input exact match to refreshed gate: " + row["path"], pin(row) == pin(trusted_by_path[row["path"]]))
        for stage, receipt in zip(request["stages"], source_review["linter_runs"]):
            check("executed lint stage preserved: " + stage["id"], receipt["stage"] == stage["id"]
                  and receipt["exit_code"] == 0 and receipt["verdict"]["ok"] is True and receipt["verdict"]["errors"] == [])
            fields = ["type", "problem", "theorem", "imports", "target"]
            if "module" in stage["expected"]:
                fields.append("module")
            check("executed exact lint contract bound: " + stage["id"], all(receipt["verdict"][k] == stage["expected"][k] for k in fields)
                  and len(receipt["verdict"].get("hypotheses", [])) == stage["hypothesis_count"])
            for stream in ("stdout", "stderr"):
                raw = (BASE / "peer-ae6d33ac" / receipt[stream]).read_bytes()
                check("retained raw lint stream identity: " + stage["id"] + "/" + stream, identity(raw) == receipt[stream + "_identity"])
        check("copied preflight report remains exact original", (GATE / "preflight/peer-root-ae6d33ac/report.json").read_bytes()
              == (BASE / "peer-ae6d33ac/report.json").read_bytes())
        workflow = gate_bytes["e107-packet-group0-df99.yml"].decode()
        expected_workflow = (OLD / "e107-packet-group0-df99.yml").read_text().replace(
            "lemmas/E107Session82f0/Prototype/Root.lean", "lemmas/E107Session8f15/Root.lean").replace(PREVIOUS_UPSTREAM, UPSTREAM)
        check("workflow delta exactly two Root paths and immutable upstream ref", workflow == expected_workflow)
        y = yaml.load(workflow, Loader=yaml.BaseLoader)
        check("workflow permissions read-only", y["permissions"] == {"contents": "read"})
        job = y["jobs"]["canonical"]
        check("exact hosted runner and timeout", job["runs-on"] == "ubuntu-24.04" and job["timeout-minutes"] == "335")
        steps = job["steps"]
        actions = [s["uses"] for s in steps if "uses" in s]
        check("all external actions use exact reviewed commits", actions == ["actions/checkout@11d5960a326750d5838078e36cf38b85af677262"] * 3
              + ["actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"])
        checkouts = [s["with"] for s in steps if s.get("uses", "").startswith("actions/checkout@")]
        check("checkout repositories and immutable refs bound", checkouts[0]["path"] == "driver"
              and checkouts[1]["repository"] == "lefttosolve2/open-math-agents" and checkouts[1]["ref"] == UPSTREAM
              and checkouts[2]["repository"] == request["runtime"]["repository"] and checkouts[2]["ref"] == request["runtime"]["commit"])
        check("no checkout retains write credentials", all(s["persist-credentials"] == "false" for s in checkouts))
        check("trigger only correct shared E107 branch", y["on"]["push"]["branches"] == ["swarm/problem-Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2"])
        expected_paths = ["verification/e107-reduced-9538/session-df99/group0/gate/check.py",
                          "verification/e107-reduced-9538/session-df99/group0/gate/request.json", request["workflow_path"]]
        expected_paths += [r["source_path"] for r in sources]
        check("trigger paths exactly reviewed gate and source scope", y["on"]["push"]["paths"] == expected_paths)
        check("official runtime archive and cache preserve pins", request["runtime"]["lean_archive_sha256"] in workflow
              and "https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst" in workflow
              and "lake exe cache get" in workflow)
        upload = steps[-1]
        check("all success and failure evidence retained", upload["if"] == "always()"
              and upload["with"]["retention-days"] == "30" and upload["with"]["if-no-files-found"] == "error"
              and "${{ runner.temp }}/result/" in upload["with"]["path"]
              and "driver/verification/e107-reduced-9538/session-df99/group0/gate/" in upload["with"]["path"])
        for name, raw in gate_bytes.items():
            check("final artifact stable throughout review: " + name, raw == (GATE / name).read_bytes())
        report["status"] = "INDEPENDENT_GATE_REVIEW_PASS_CANONICAL_EXECUTION_PENDING"
        return 0
    except Exception as exc:
        report["status"] = "REVIEW_FAILED"
        report["exception"] = repr(exc)
        return 1
    finally:
        report["finished_utc"] = dt.datetime.now(dt.timezone.utc).isoformat()
        report["passed_checks"] = sum(c["passed"] for c in checks)
        report["failed_checks"] = sum(not c["passed"] for c in checks)
        report["review_script"] = identity(Path(__file__).read_bytes())
        save(OUT / "report.json", report)
        print(json.dumps({"status": report["status"], "passed_checks": report["passed_checks"],
                          "failed_checks": report["failed_checks"], "exception": report.get("exception"),
                          "report": str(OUT / "report.json")}, indent=2))


if __name__ == "__main__":
    raise SystemExit(main())
