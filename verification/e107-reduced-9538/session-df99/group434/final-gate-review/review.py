#!/usr/bin/env python3
"""Independent read-only review of final Group434 source and gate binding."""
import ast
import copy
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import yaml

ROOT = Path(__file__).resolve().parent.parent.parent
OUT = Path(__file__).resolve().parent
GATE = ROOT / "audit/group434-gate-df99"
BASE = ROOT / "audit/group0-gate-df99"
WORK = ROOT / "e107"
UPSTREAM_REPO = ROOT / "open-math-agents"
SOURCE = "e33092fcc68cbfa085382c39608d55364a2ec4ce"
CLAIM = "ba5aeef56e13f7b87884bb4da4d8c8e8810214a9"
UPSTREAM = "e0cfb9bcffad8152b98f78575076cb4d168872e7"
PRIOR_UPSTREAM = "b91f71606d8d9939e7af985a31ccbe36a5a54818"
PINS = {
    "check.py": "9f9e8da62fdeff30798126c3e7effafc83c3943b88f0659acdefb6a840515685",
    "request.json": "bac1b589b500a911fbcbfcc838e5c727afb1ccd6ade7f021b9f0d278cd3a3876",
    "e107-packet-group434-df99.yml": "8493616be4c729512fc7c90a33fbf85f1d27c7e15a26bf7fd73db921b8867d2e",
}
BASE_PINS = {
    "check.py": "96b36bd55fd15e7e69f80b8d179c83a7362345a6c5fe49186549ddb7081c2f99",
    "request.json": "80dffce6dd3b3cc6dabf0a21cc3f8b0b2711c4d8f82524c059ac3f32a2d768d2",
    "e107-packet-group0-df99.yml": "5d36b0fbe4eec62bda95c49e8908e2fccd3306abbabb501f10df6c2fa3c33c81",
}


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def pin(row):
    return {k: row[k] for k in ("bytes", "sha256", "git_blob")}


def git(repository, *args):
    return subprocess.check_output(["git", "-C", str(repository), *args],
                                   env=dict(os.environ, GIT_NO_LAZY_FETCH="1"))


def save(path, value):
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n")


def main():
    checks = []
    report = {"schema": "group434-independent-final-review-v1", "reviewer_session": "sess-20261214-0410-df99",
              "source_commit": SOURCE, "claim_commit": CLAIM, "upstream_commit": UPSTREAM,
              "started_utc": dt.datetime.now(dt.timezone.utc).isoformat(), "checks": checks,
              "new_lean_execution": False, "duplicate_lint_execution": False,
              "workflow_activated": False, "canonical_acceptance_claimed": False, "group434_proved": False}

    def check(label, condition, detail=None):
        checks.append({"check": label, "passed": bool(condition), "detail": detail})
        if not condition:
            raise AssertionError(label)

    try:
        raw = {name: (GATE / name).read_bytes() for name in PINS}
        before = {name: (BASE / name).read_bytes() for name in BASE_PINS}
        for label, values, pins in (("final", raw, PINS), ("independently reviewed Group0 baseline", before, BASE_PINS)):
            for name, data in values.items():
                check(label + " immutable artifact: " + name, identity(data)["sha256"] == pins[name])
        report["manifest"] = {name: identity(data) for name, data in raw.items()}
        report["baseline_manifest"] = {name: identity(data) for name, data in before.items()}
        req, old = json.loads(raw["request.json"]), json.loads(before["request.json"])
        check("correct enabled scope and immutable ownership", req["schema"] == "e107-group434-stock-native-v1"
              and req["enabled"] is True and req["session"] == "sess-20261214-0410-df99"
              and req["claim_commit"] == CLAIM and req["provenance"]["source_commit"] == SOURCE
              and req["provenance"]["source_binding_status"] == "IMMUTABLE")
        check("claim is ancestor of source checkpoint", subprocess.run(
            ["git", "-C", str(WORK), "merge-base", "--is-ancestor", CLAIM, SOURCE], capture_output=True).returncode == 0)
        for key in ("runtime", "canonical", "execution", "proof_source_cap_bytes"):
            check("critical policy unchanged: " + key, req[key] == old[key])
        check("read-only peer Root source and all contracts unchanged", req["stages"][0] == old["stages"][0]
              and req["provenance"]["root_compatibility"] == old["provenance"]["root_compatibility"])
        check("latest immutable upstream selected", req["upstream"]["commit"] == UPSTREAM)
        check("all 103 trusted source pins unchanged", req["upstream"]["trusted_files"] == old["upstream"]["trusted_files"]
              and len(req["upstream"]["trusted_files"]) == 103)
        check("complete tools tree unchanged", req["upstream"]["tools_tree"] == old["upstream"]["tools_tree"]
              == git(UPSTREAM_REPO, "rev-parse", UPSTREAM + ":tools").decode().strip())
        check("actual latest tools/data diff empty", git(UPSTREAM_REPO, "diff", PRIOR_UPSTREAM, UPSTREAM, "--", "tools", "data") == b"")
        trusted = req["upstream"]["trusted_files"] + req["canonical"]
        check("109 distinct pinned tool/data/ancestor files", len(trusted) == len({r["path"] for r in trusted}) == 109)
        for row in trusted:
            check("actual latest immutable input: " + row["path"], identity(git(UPSTREAM_REPO, "show", UPSTREAM + ":" + row["path"])) == pin(row))
        stages, validation, audits = req["stages"], req["validation_sources"], req["audits"]
        sources = stages + validation
        check("six stock stage IDs/types/hypothesis inventory", [r["id"] for r in stages]
              == ["root", "quadrant", "intermediate", "leaf16", "leaf17", "leaf18"]
              and [r["expected"]["type"] for r in stages] == ["reduction"] * 3 + ["step"] * 3
              and [r["hypothesis_count"] for r in stages] == [4, 4, 3, 0, 0, 0])
        check("exact four validation roles", [r["id"] for r in validation] == ["wrapper16", "wrapper17", "wrapper18", "close_group"])
        source_bytes = {}
        for row in sources:
            data = git(WORK, "show", SOURCE + ":" + row["source_path"])
            source_bytes[row["id"]] = data
            check("actual immutable source pin: " + row["id"], identity(data) == pin(row))
            check("exact source imports: " + row["id"], re.findall(rb"^import ([A-Za-z0-9_.]+)\s*$", data, re.M)
                  == [m.encode() for m in row["imports"]])
            check("original source cap respected: " + row["id"], len(data) <= req["proof_source_cap_bytes"] == 524288)
        original_rows = req["provenance"]["original_sources"]
        original_bytes = {}
        for row in original_rows:
            data = git(WORK, "show", req["provenance"]["original_packet_commit"] + ":" + row["source_path"])
            original_bytes[row["id"]] = data
            check("authenticated original packet source: " + row["id"], identity(data) == pin(row))
        for current, original_id in (("quadrant", "reduction03"), ("intermediate", "reduction07"),
                                     ("leaf16", "leaf16"), ("leaf17", "leaf17"), ("leaf18", "leaf18")):
            original, candidate = original_bytes[original_id], source_bytes[current]
            # The only original-source change is the first genuine module comment marker.
            location = original.index(b"/-") + 2
            check("exact one-byte header repair: " + current,
                  candidate == original[:location] + b"!" + original[location:])
        for leaf, wrapper in zip(stages[3:], validation[:3]):
            original, candidate = source_bytes[leaf["id"]], source_bytes[wrapper["id"]]
            opening = ("namespace " + wrapper["namespace"] + "\n\n").encode()
            ending = ("\nend " + wrapper["namespace"] + "\n").encode()
            check("unique namespace wrapper and exact inverse: " + wrapper["id"], candidate.count(opening) == 1
                  and candidate.endswith(ending) and candidate[:-len(ending)].replace(opening, b"", 1) == original
                  and len(candidate) - len(original) == 64)
            check("wrapper targets original exact sibling", wrapper["target"] == leaf["expected"]["target"])
        quadrant_namespace = stages[1]["expected"]["theorem"].removesuffix(".main")
        target = quadrant_namespace + ".H4"
        check("exact unconditional quadrant.H4 target", stages[2]["expected"]["target"] == validation[-1]["target"] == target
              and validation[-1]["hypothesis_count"] == 0)
        check("exact group range in real quadrant", b"def H4 : Prop := \xe2\x88\x80 i : Nat, 434 \xe2\x89\xa4 i \xe2\x86\x92 i < 512 \xe2\x86\x92 RawRefuted i" in source_bytes["quadrant"])
        expected_closure = ("theorem closed : " + target + " :=\n  " + stages[2]["expected"]["theorem"] + "\n"
                            + "".join("    " + r["theorem"] + "\n" for r in validation[:3])).encode()
        check("closure exactly applies original main to three original solutions without premises",
              expected_closure in source_bytes["close_group"] and source_bytes["close_group"].count(b"theorem ") == 2)
        # The second 'theorem ' occurrence is prose in the original credit comment.
        check("closure owns exact namespace and disables implicit variables",
              b"namespace E107Group434Df99\n" in source_bytes["close_group"]
              and b"set_option autoImplicit false\nset_option relaxedAutoImplicit false\n" in source_bytes["close_group"])
        counts = {"stock_stages": len(stages), "native_compiler_kernel_pairs": len(sources) + len(audits),
                  "exact_type_examples": sum(len(r["examples"]) for r in audits),
                  "ordered_axiom_reports": sum(len(r["axiom_names"]) for r in audits)}
        counts["raw_commands"] = counts["stock_stages"] + counts["native_compiler_kernel_pairs"] * 2
        check("complete six/14/16/28/34 inventory", list(counts.values()) == [6, 14, 16, 28, 34])
        report["required_counts"] = counts
        def exact_type(stage):
            ns = stage["expected"]["theorem"].removesuffix(".main")
            return " → ".join([ns + ".H" + str(i) for i in range(1, stage["hypothesis_count"] + 1)] + [stage["expected"]["target"]])
        root_ns = stages[0]["expected"]["theorem"].removesuffix(".main")
        shared_axioms = [root_ns + "." + n for n in ("main", "refuted_iff_raw", "trace_start", "trace_extend", "trace_finalize")]
        shared_axioms += [stages[1]["expected"]["theorem"], stages[2]["expected"]["theorem"]]
        for leaf, audit in zip(stages[3:], audits[:3]):
            examples = [{"type": exact_type(row), "term": row["expected"]["theorem"]} for row in stages[:3]]
            examples.append({"type": leaf["expected"]["target"], "term": "OMA.solution"})
            check("original leaf exact type/axiom audit: " + leaf["id"], audit["id"] == leaf["id"]
                  and audit["imports"] == [leaf["module"]] and audit["examples"] == examples
                  and audit["axiom_names"] == shared_axioms + ["OMA.solution"])
        check("combined exact type/axiom audit", audits[-1]["id"] == "combined"
              and audits[-1]["imports"] == [validation[-1]["module"]]
              and audits[-1]["examples"] == [{"type": r["target"], "term": r["theorem"]} for r in validation]
              and audits[-1]["axiom_names"] == [r["theorem"] for r in validation])
        substitutions = [("Group0", "Group434"), ("group0", "group434"), ("leaf00", "leaf16"), ("leaf01", "leaf17"),
                         ("leaf02", "leaf18"), ("wrapper00", "wrapper16"), ("wrapper01", "wrapper17"), ("wrapper02", "wrapper18"),
                         ("Leaf00", "Leaf16"), ("Leaf01", "Leaf17"), ("Leaf02", "Leaf18"), ("_82f0", "_Df99"),
                         ("[4, 2, 3, 0, 0, 0]", "[4, 4, 3, 0, 0, 0]"), ("quadrant.H1 composition", "quadrant.H4 composition"),
                         ("Only cases0 through162 close", "Only cases434 through511 close")]
        expected_driver = before["check.py"].decode()
        for a, b in substitutions:
            expected_driver = expected_driver.replace(a, b)
        check("entire driver is only exact reviewed scope substitution", raw["check.py"].decode() == expected_driver)
        old_helpers = {n.name: ast.dump(n) for n in ast.walk(ast.parse(before["check.py"])) if isinstance(n, ast.FunctionDef) and n.name != "main"}
        helpers = {n.name: ast.dump(n) for n in ast.walk(ast.parse(raw["check.py"])) if isinstance(n, ast.FunctionDef) and n.name != "main"}
        check("all 17 actual helper ASTs unchanged", helpers == old_helpers and len(helpers) == 17)
        report["unchanged_helpers"] = sorted(helpers)
        report["complete_driver_scope_substitutions"] = substitutions
        check("only Group434 scope can be closed", req["provenance"]["groups_closed_if_gate_passes"] == [434, 512]
              and req["provenance"]["root_problem_proved"] is False and req["native_seed_stock_stage"] == "leaf18")
        lint_dir = GATE / "preflight/worktree-v1"
        lint = json.loads((lint_dir / "audit.json").read_bytes())
        check("actual original six-stage lint audit passed without claiming Lean", lint["status"] == "PASS_STATIC_LINT_ONLY"
              and lint["upstream_commit"] == PRIOR_UPSTREAM and lint["trusted_inputs_unchanged"] is True
              and lint["lean_executed"] is False and lint["canonical_stock_acceptance_claimed"] is False)
        by_path = {r["path"]: r for r in trusted}
        check("thirteen exact original lint inputs", len(lint["trusted_inputs"]) == 13)
        for row in lint["trusted_inputs"]:
            check("actual lint input bound to current immutable input: " + row["path"], pin(row) == pin(by_path[row["path"]])
                  == identity((lint_dir / row["path"]).read_bytes()))
        check("six actual lint stage records", len(lint["stages"]) == 6)
        for stage, result in zip(stages, lint["stages"]):
            check("actual executed lint stage/source: " + stage["id"], result["id"] == stage["id"]
                  and pin(result["source"]) == pin(stage) and result["source_path"] == stage["source_path"]
                  and result["argv"] == ["python3", "-I", "tools/lint.py", stage["path"], "data/catalog.json"]
                  and result["exit_code"] == 0 and result["passed"] is True)
            verdict = result["verdict"]
            check("actual lint exact contract: " + stage["id"], verdict["ok"] is True and verdict["errors"] == []
                  and all(verdict[k] == stage["expected"][k] for k in ("type", "problem", "theorem", "imports", "target"))
                  and len(verdict.get("hypotheses", [])) == stage["hypothesis_count"])
            for stream in ("stdout", "stderr"):
                data = (lint_dir / result[stream]).read_bytes()
                check("actual raw lint stream identity: " + stage["id"] + "/" + stream, identity(data) == result[stream + "_identity"])
                if stream == "stderr":
                    check("actual lint stderr empty: " + stage["id"], data == b"")
                else:
                    check("actual lint stdout is recorded verdict: " + stage["id"], json.loads(data) == verdict)
        binding = json.loads((GATE / "preflight-binding.json").read_bytes())
        check("binding receipt makes no duplicate execution or acceptance claim", binding["source_commit"] == SOURCE
              and binding["upstream_commit"] == UPSTREAM and binding["duplicate_lint_run_performed"] is False
              and binding["lean_executed"] is False and binding["canonical_stock_acceptance_claimed"] is False)
        old_workflow = yaml.load(before["e107-packet-group0-df99.yml"], Loader=yaml.BaseLoader)
        workflow = yaml.load(raw["e107-packet-group434-df99.yml"], Loader=yaml.BaseLoader)
        def scope_map(value):
            if isinstance(value, dict): return {k: scope_map(v) for k, v in value.items()}
            if isinstance(value, list): return [scope_map(v) for v in value]
            if isinstance(value, str): return value.replace("Group0", "Group434").replace("group0", "group434").replace("Case255", "Case373").replace(PRIOR_UPSTREAM, UPSTREAM)
            return value
        expected_workflow = scope_map(old_workflow)
        gate_path = "verification/e107-reduced-9538/session-df99/group434/gate"
        expected_workflow["on"]["push"]["paths"] = [gate_path + "/check.py", gate_path + "/request.json", req["workflow_path"]] + [r["source_path"] for r in sources]
        expected_workflow["jobs"]["canonical"]["steps"][1]["with"]["sparse-checkout"] = "\n".join([
            "/" + gate_path + "/", "/" + stages[0]["source_path"], "/" + stages[1]["source_path"],
            "/lemmas/E107SessionDf99/PacketGroups/Group434/", "/" + req["workflow_path"], ""])
        check("entire workflow adapts only exact scope paths and immutable upstream ref", workflow == expected_workflow)
        check("workflow remains read-only with original runner/budget", workflow["permissions"] == {"contents": "read"}
              and workflow["jobs"]["canonical"]["runs-on"] == "ubuntu-24.04" and workflow["jobs"]["canonical"]["timeout-minutes"] == "335")
        steps = workflow["jobs"]["canonical"]["steps"]
        check("all external action pins preserved", [s["uses"] for s in steps if "uses" in s]
              == ["actions/checkout@11d5960a326750d5838078e36cf38b85af677262"] * 3
              + ["actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"])
        check("success and failure artifacts always retained", steps[-1]["if"] == "always()"
              and steps[-1]["with"]["if-no-files-found"] == "error" and steps[-1]["with"]["retention-days"] == "30")
        for name, data in raw.items():
            check("final artifact remained frozen during review: " + name, data == (GATE / name).read_bytes())
        report["status"] = "INDEPENDENT_FINAL_GATE_REVIEW_PASS_CANONICAL_EXECUTION_PENDING"
        return 0
    except Exception as exc:
        report["status"] = "REVIEW_FAILED"
        report["exception"] = repr(exc)
        return 1
    finally:
        report["passed_checks"] = sum(c["passed"] for c in checks)
        report["failed_checks"] = sum(not c["passed"] for c in checks)
        report["finished_utc"] = dt.datetime.now(dt.timezone.utc).isoformat()
        report["review_script"] = identity(Path(__file__).read_bytes())
        save(OUT / "report.json", report)
        print(json.dumps({k: report[k] for k in ("status", "passed_checks", "failed_checks")}, indent=2))


if __name__ == "__main__":
    raise SystemExit(main())
