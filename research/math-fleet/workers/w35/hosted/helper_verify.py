#!/usr/bin/env python3
"""Compile six immutable W35 helpers; this never certifies the catalogue target."""
import argparse
from datetime import datetime, timezone
import importlib.util
import json
import os
from pathlib import Path
import re
import secrets
import shutil
import sys


def load_shared():
    path = Path(__file__).resolve().with_name("verify.py")
    spec = importlib.util.spec_from_file_location("w35_pinned_verify", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


V = load_shared()
QS = (7873, 8513, 8761, 9433, 9473, 9833)
HELPER_ROOT = V.WORKER + "helpers/"
HOSTED_ROOT = V.WORKER + "hosted/"
WORKFLOW = ".github/workflows/math-fleet-w35-helper-check.yml"
TARGET = "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R3.H1.R1.H2.R1.H1"


def masked_source(source):
    """Mask nested Lean comments; this narrow format rejects quoted code."""
    chars = list(source)
    i, length = 0, len(source)
    while i < length:
        if source.startswith("--", i):
            end = source.find("\n", i)
            end = length if end < 0 else end
        elif source.startswith("/-", i):
            depth, end = 1, i + 2
            while end < length and depth:
                if source.startswith("/-", end):
                    depth, end = depth + 1, end + 2
                elif source.startswith("-/", end):
                    depth, end = depth - 1, end + 2
                else:
                    end += 1
            V.require(depth == 0, "unterminated Lean block comment")
        elif source[i] in {'"', '«', '»'}:
            raise ValueError("strings and quoted identifiers are outside this narrow helper format")
        else:
            i += 1
            continue
        for j in range(i, min(end, length)):
            if chars[j] != "\n":
                chars[j] = " "
        i = end
    return "".join(chars)


def inspect_theorem_source(source):
    """Support only the explicit, single-namespace theorem files in this packet."""
    code = masked_source(source)
    V.require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|elab|macro|syntax|"
                            r"initialize|builtin_initialize|run_tac|run_cmd|run_meta|run_elab|"
                            r"attribute|opaque|def|instance)\b", code),
              "unsupported declaration or proof shortcut in helper")
    V.require(not re.search(r"(?m)^\s*#", code), "helper may not emit command output")
    imports = re.findall(r"(?m)^import ([A-Za-z0-9_.]+)\s*$", code)
    V.require(len(imports) == 1 and imports[0].startswith("OMAReductions.R_Erdos1052_erdos_1052_"),
              "helper must import exactly one canonical Erdos1052 ancestor")
    V.require(re.findall(r"(?m)^namespace\s+(\S+)\s*$", code) == ["OMA.W35"],
              "helper must have exactly the namespace OMA.W35")
    V.require(re.findall(r"(?m)^end(?:\s+(\S+))?\s*$", code) == ["OMA.W35"],
              "helper must close exactly its declared namespace")
    V.require(not re.search(r"\b(?:private|protected)\s+(?:theorem|lemma)\b", code),
              "private helper declarations are outside this narrow packet format")
    declarations = re.findall(r"(?m)^(?:theorem|lemma)\s+([A-Za-z][A-Za-z0-9_']*)\b", code)
    all_declarations = re.findall(r"\b(?:theorem|lemma)\s+([A-Za-z][A-Za-z0-9_']*)\b", code)
    V.require(declarations and declarations == all_declarations and len(set(declarations)) == len(declarations),
              "unsupported nested, qualified, or duplicate theorem declaration")
    options = re.findall(r"\bset_option\s+(\S+)\s+([^\n]+)", code)
    V.require(len(options) == len(re.findall(r"\bset_option\b", code)), "unparsed helper compiler option")
    for name, value in options:
        V.require(name in {"maxRecDepth", "maxHeartbeats"} and re.fullmatch(r"[0-9]+(?:\s+in)?\s*", value),
                  "unsupported helper compiler option")
    for line in code.splitlines():
        if line and not line[0].isspace():
            V.require(re.match(r"(?:import|namespace|end|open|set_option|theorem|lemma)\b", line),
                      "unsupported top-level helper command: " + line[:80])
    return imports[0], ["OMA.W35." + name for name in declarations]


def inspect_helper(source, q):
    module, declarations = inspect_theorem_source(source)
    V.require("OMA.W35.w35_k_q" + str(q) in declarations, "missing exact exponent helper")
    return module, declarations


def validate_packet(packet):
    V.require(packet.get("schema_version") == 1 and packet.get("scope") == "helper_validation_only",
              "wrong helper packet format")
    V.require(packet.get("official_checked") is False and packet.get("target_complete") is False,
              "helper packet must not claim official checking or target completion")
    V.require(packet.get("target_id") == TARGET, "wrong research target context")
    V.require(packet.get("checker_commit") == V.CHECKER and packet.get("formal_commit") == V.FORMAL,
              "helper packet has different pins")
    helpers = packet["helpers"]
    V.require([item["q"] for item in helpers] == list(QS), "packet must contain exactly the six requested helpers")
    names = []
    for item in helpers:
        q = item["q"]
        V.require(item["source"] == HELPER_ROOT + "Chain" + str(q) + ".lean", "unexpected helper source path")
        V.require(re.fullmatch(r"[0-9a-f]{64}", item["sha256"]) is not None, "invalid helper source hash")
        V.require(item["balance_theorem"] == "OMA.W35.w35_k_q" + str(q), "wrong balance theorem identity")
        names.extend(item["declarations"])
    V.require(len(names) == len(set(names)), "helpers declare overlapping theorem names")
    return helpers


def canonical_module_paths(checker, modules):
    mapping = {name: [] for name in modules}
    for path in V.git(checker, "ls-tree", "-r", "--name-only", "HEAD", "--", "reductions").splitlines():
        if path.endswith(".lean"):
            module = "OMAReductions.R_" + re.sub(r"[^A-Za-z0-9]", "_", Path(path).stem)
            if module in mapping:
                mapping[module].append(path)
    V.require(all(len(paths) == 1 for paths in mapping.values()), "ambiguous or missing canonical ancestor")
    return {module: paths[0] for module, paths in mapping.items()}


def restore_original(checker, mapping, results, env):
    """Call the unchanged helper with HEAD, never its CLI default HEAD^1."""
    wrapper = results / "restore-prerequisites.py"
    wrapper.write_text('import json, os, runpy, sys\n'
                       'from pathlib import Path\n'
                       'root = Path(sys.argv[1]).resolve()\n'
                       'os.chdir(root)\n'
                       'original = runpy.run_path(str(root / "tools/proof_checkout.py"))\n'
                       'original["restore"](json.loads(sys.argv[2]), "HEAD")\n')
    command = ["python3", "-I", str(wrapper), str(checker), json.dumps(sorted(mapping.values()))]
    V.require(V.invoke(command, checker, results, "restore-prerequisites", env, 180) == 0,
              "original prerequisite restoration failed")
    V.write_json(results / "restored-prerequisites.json", {
        "method": "unchanged tools/proof_checkout.py restore(paths, HEAD)",
        "commit": V.CHECKER, "module_sources": mapping,
        "files": [V.canonical_record(checker, path) for path in sorted(mapping.values())],
    })


def original_library_configuration(checker, formal, results, env):
    """Execute the exact configure_library function from pinned check.sh."""
    original = (checker / "tools/check.sh").read_text()
    matches = list(re.finditer(r"(?ms)^configure_library\(\) \{\n.*?^\}\n", original))
    V.require(len(matches) == 1, "cannot locate original configure_library function")
    function = matches[0].group(0)
    script = results / "configure-libraries.sh"
    script.write_text("#!/usr/bin/env bash\nset -euo pipefail\nROOT=\"$1\"\ncd \"$2\"\n" + function +
                      "configure_library reductions OMAReductions\nconfigure_library statements OMAStatements\n")
    V.write_json(results / "library-configuration-origin.json", {
        "source": "tools/check.sh", "checker_commit": V.CHECKER,
        "function_sha256": V.sha256(function.encode()),
        "source_start_line": original[:matches[0].start()].count("\n") + 1,
        "source_end_line": original[:matches[0].end()].count("\n"),
    })
    V.require(V.invoke(["bash", str(script), str(checker), str(formal)], formal, results,
                       "configure-libraries", env, 90) == 0, "original library configuration failed")
    shutil.copyfile(formal / "lakefile.toml", results / "configured-lakefile.toml")
    return V.sha256((formal / "lakefile.toml").read_bytes())


def staged_helper(source, item):
    q = item["q"]
    # Root-qualified expected types avoid accidentally using a shadow declaration.
    guard = f'''
example {{m : _root_.Nat}} {{P : _root_.Finset _root_.Nat}}
    (hP : ∀ p ∈ P, _root_.Nat.Prime p ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * {q}) + 1 ∣ 2 ^ m + 1) : _root_.False :=
  _root_.OMA.W35.w35_k_q{q} hP E hd
'''
    return append_axiom_audit(source.rstrip() + "\n" + guard, item["declarations"])


def append_axiom_audit(text, declarations):
    audit = []
    for theorem in declarations:
        nonce = "W35_HELPER_AUDIT_" + secrets.token_hex(16)
        marker_line = text.count("\n") + 1
        text += '#print "' + nonce + '"\n#print axioms _root_.' + theorem + "\n"
        audit.append({"theorem": theorem, "nonce": nonce,
                      "marker_line": marker_line, "report_line": marker_line + 1})
    return text, audit


def parse_axioms(path, filename, audit):
    messages = []
    for line in path.read_text(encoding="utf-8", errors="replace").splitlines():
        try:
            message = json.loads(line)
        except ValueError:
            continue
        if isinstance(message, dict) and isinstance(message.get("data"), str):
            messages.append(message)
    V.require(not any(m.get("severity") == "error" for m in messages), "Lean reported an error")

    def at(message, line):
        position = message.get("pos")
        return (message.get("fileName") == filename and message.get("severity") == "information"
                and not message.get("caption") and isinstance(position, dict)
                and position.get("line") == line and position.get("column") == 0)

    result = {}
    for record in audit:
        marks = [i for i, m in enumerate(messages)
                 if m["data"] == record["nonce"] and at(m, record["marker_line"])]
        V.require(len(marks) == 1, "missing or ambiguous helper audit marker: " + record["theorem"])
        reports = [m for m in messages[marks[0] + 1:] if at(m, record["report_line"])]
        V.require(len(reports) == 1, "missing or ambiguous positioned axiom report: " + record["theorem"])
        report = reports[0]["data"].rstrip()
        quoted = re.escape("'" + record["theorem"] + "'")
        if re.fullmatch(quoted + r" does not depend on any axioms", report):
            axioms = set()
        else:
            match = re.fullmatch(quoted + r" depends on axioms: \[([^\]]*)\]", report)
            V.require(match is not None, "malformed axiom report: " + record["theorem"])
            axioms = {a.strip() for a in match[1].replace("\n", " ").split(",") if a.strip()}
        V.require(axioms <= V.ALLOWED, "forbidden transitive helper axioms: " + ", ".join(sorted(axioms - V.ALLOWED)))
        result[record["theorem"]] = sorted(axioms)
    return result


def helper_profile():
    """Default behavior remains the six exact balance helpers."""
    return {
        "kind": "helper", "collection": "helpers", "scope": "helper_validation_only",
        "identity_key": "q", "manifest": HOSTED_ROOT + "helper_packet.json",
        "workflow": WORKFLOW, "extra_tools": [], "validate": validate_packet,
        "inspect": lambda source, item: inspect_helper(source, item["q"]), "stage": staged_helper,
    }


def main(profile=None):
    # Supplemental theorem packets reuse all pinned setup and audit operations.
    # Their profile only selects immutable sources, exact type guards and labels.
    profile = helper_profile() if profile is None else profile
    kind, collection = profile["kind"], profile["collection"]
    checked_key = collection + "_checked"
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("evidence", "checker", "formal", "results"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--manifest", default=profile["manifest"])
    args = parser.parse_args()
    evidence, checker, formal, results = [p.resolve() for p in (args.evidence, args.checker, args.formal, args.results)]
    results.mkdir(parents=True, exist_ok=True)
    outcome = {"scope": profile["scope"], "official_checked": False, "target_complete": False,
               "upstream_merged": False, checked_key: False, "status": "infrastructure_fault",
               "target_id": TARGET, "checker_commit": V.CHECKER, "formal_commit": V.FORMAL,
               "github_run_id": os.environ.get("GITHUB_RUN_ID"),
               "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT")}
    try:
        manifest_path = V.safe_file(evidence, args.manifest)
        packet = V.read_json(manifest_path)
        helpers = profile["validate"](packet)
        outcome["evidence_commit"] = V.git(evidence, "rev-parse", "HEAD")
        V.require(not os.environ.get("GITHUB_SHA") or outcome["evidence_commit"] == os.environ["GITHUB_SHA"],
                  "evidence differs from workflow commit")
        V.require(V.git(checker, "rev-parse", "HEAD") == V.CHECKER, "wrong canonical checker commit")
        V.require(V.git(formal, "rev-parse", "HEAD") == V.FORMAL, "wrong Formal Conjectures commit")
        V.require(not V.git(formal, "diff", "--name-only", "HEAD", "--"), "formal checkout starts modified")
        V.require(V.read_json(checker / "data/catalog.json")["meta"]["upstreamCommit"] == V.FORMAL,
                  "checker requires a different runtime")
        packet_record = V.canonical_record(evidence, args.manifest)
        shutil.copyfile(manifest_path, results / (kind + "_packet.json"))
        evidence_tools = [HOSTED_ROOT + "helper_verify.py", HOSTED_ROOT + "verify.py",
                          HOSTED_ROOT + "elan-init.sh", profile["workflow"]] + profile["extra_tools"]
        tool_records = [V.canonical_record(evidence, path) for path in evidence_tools]
        V.write_json(results / "evidence-tools.json", tool_records)
        for path in evidence_tools:
            shutil.copyfile(evidence / path, results / Path(path).name)
        trusted_before = [V.canonical_record(checker, path) for path in V.TRUSTED]
        V.write_json(results / "trusted-before.json", trusted_before)
        candidates = []
        for item in helpers:
            path = V.safe_file(evidence, item["source"])
            record = V.canonical_record(evidence, item["source"])
            V.require(record["sha256"] == item["sha256"] and record["bytes"] <= 524288,
                      "helper hash or size mismatch")
            module, declarations = profile["inspect"](path.read_text(), item)
            V.require(module == item["required_module"] and declarations == item["declarations"],
                      "helper declaration or import list differs from manifest")
            destination = results / (kind + "-sources") / path.name
            destination.parent.mkdir(exist_ok=True)
            shutil.copyfile(path, destination)
            candidates.append(record)
        V.write_json(results / "candidate-identities.json", candidates)
        env = {k: v for k, v in os.environ.items() if not k.startswith(("OMA_", "GH_", "GITHUB_", "ACTIONS_"))
               and k not in {"GIT_ASKPASS", "SSH_ASKPASS", "PYTHONPATH", "PYTHONHOME", "LEAN_PATH", "LEAN_SRC_PATH"}}
        env.update(OMA_FC=str(formal), OMA_CHECK_GIT_SOURCE="1")
        V.write_json(results / (kind + "-environment.json"), {"OMA_FC": str(formal), "OMA_CHECK_GIT_SOURCE": "1"})
        V.require(V.sha256((formal / "lake-manifest.json").read_bytes()) == V.MANIFEST_SHA256,
                  "wrong pre-cache manifest")
        V.require((formal / "lean-toolchain").read_text().strip() == V.TOOLCHAIN, "wrong Lean toolchain")
        V.require(V.invoke(["lake", "exe", "cache", "get"], formal, results, "cache", env, 1200) == 0,
                  "cache setup failed")
        runtime_before = V.runtime_snapshot(formal)
        V.write_json(results / "runtime-before.json", runtime_before)
        V.require(V.invoke(["lean", "--version"], formal, results, "lean-version", env, 60) == 0,
                  "Lean version failed")
        version = (results / "lean-version.stdout.log").read_text()
        V.require("version 4.33.1," in version and V.COMPILER[:8] in version, "wrong compiler identity")
        V.require(V.invoke(["elan", "which", "lean"], formal, results, "lean-location", env, 60) == 0,
                  "Lean location failed")
        compiler = Path((results / "lean-location.stdout.log").read_text().strip())
        V.write_json(results / "compiler.json", {"version": version.strip(), "sha256": V.sha256(compiler.read_bytes())})
        modules = sorted({item["required_module"] for item in helpers})
        mapping = canonical_module_paths(checker, modules)
        restore_original(checker, mapping, results, env)
        configured_hash = original_library_configuration(checker, formal, results, env)
        for i, module in enumerate(modules):
            command = ["lean", "--run", str(checker / "tools/oma_stage.lean"), str(checker), module, "--git"]
            V.require(V.invoke(command, formal, results, "stage-" + str(i), env, 60) == 0,
                      "original ancestor staging failed")
            V.archive_staged_modules(checker, formal, results)
            V.require(V.invoke(["lake", "build", module], formal, results, "build-ancestor-" + str(i), env, 1200) == 0,
                      "canonical ancestor build failed")
        all_axioms, helper_results = {}, []
        for item in helpers:
            identity = item[profile["identity_key"]]
            source = V.safe_file(evidence, item["source"]).read_text()
            text, audit = profile["stage"](source, item)
            filename = "OMAW35" + kind.capitalize() + "_" + str(identity) + "_" + secrets.token_hex(8) + ".lean"
            path = formal / filename
            path.write_text(text)
            staged = results / "compiled-sources" / filename
            staged.parent.mkdir(exist_ok=True)
            shutil.copyfile(path, staged)
            label = kind + "-" + str(identity)
            V.write_json(results / (label + ".audit-commands.json"), audit)
            code = V.invoke(["lake", "env", "lean", "--json", "-DautoImplicit=false",
                             "-DrelaxedAutoImplicit=false", filename], formal, results, label, env, 1800)
            result = {profile["identity_key"]: identity, "source_sha256": item["sha256"], "compiled_source_sha256": V.sha256(text.encode()),
                      "exit_code": code, "checked": False}
            errors = []
            for line in (results / (label + ".stdout.log")).read_text(errors="replace").splitlines():
                try:
                    message = json.loads(line)
                except ValueError:
                    continue
                if isinstance(message, dict) and message.get("severity") == "error":
                    errors.append(message)
            result["compiler_errors"] = errors
            if code != 0:
                result["stderr_tail"] = (results / (label + ".stderr.log")).read_text(errors="replace")[-12000:]
            helper_results.append(result)
            outcome[collection] = helper_results
            V.require(path.read_text() == text, "compiled helper source changed")
            path.unlink()
            try:
                V.require(code == 0, kind + " did not compile: " + str(identity))
                axioms = parse_axioms(results / (label + ".stdout.log"), filename, audit)
                result.update(checked=True, axioms=axioms)
                all_axioms.update(axioms)
            except Exception as error:
                result["error"] = str(error)
            V.write_json(results / (label + ".result.json"), result)
            print(json.dumps({kind + "_finished": result, "official_checked": False,
                              "target_complete": False}, sort_keys=True), flush=True)
        V.require([V.canonical_record(evidence, item["source"]) for item in helpers] == candidates,
                  "helper evidence changed during compilation")
        V.require([V.canonical_record(evidence, path) for path in evidence_tools] == tool_records,
                  "helper verifier or workflow changed during compilation")
        V.require(V.canonical_record(evidence, args.manifest) == packet_record,
                  "helper packet changed during compilation")
        V.require(V.git(checker, "rev-parse", "HEAD") == V.CHECKER, "checker revision changed")
        trusted_after = [V.canonical_record(checker, path) for path in V.TRUSTED]
        V.require(trusted_after == trusted_before, "canonical checker inputs changed")
        V.write_json(results / "trusted-after.json", trusted_after)
        runtime_after = V.runtime_snapshot(formal)
        V.require(runtime_after == runtime_before, "runtime revisions changed")
        V.require(V.sha256((formal / "lakefile.toml").read_bytes()) == configured_hash,
                  "library configuration changed during checking")
        V.write_json(results / "runtime-after.json", runtime_after)
        V.archive_staged_modules(checker, formal, results)
        (results / "formal-lakefile.diff").write_text(V.git(formal, "diff", "HEAD", "--", "lakefile.toml") + "\n")
        outcome["axioms"] = all_axioms
        outcome["status"] = collection + "_rejected"
        V.require(all(item["checked"] for item in helper_results), "one or more helpers failed compilation or axiom audit")
        outcome.update(status=collection + "_validated", **{checked_key: True})
    except Exception as error:
        outcome["error"] = str(error)
    finally:
        # These flags are deliberately invariant even when every helper succeeds.
        outcome.update(official_checked=False, target_complete=False, upstream_merged=False,
                       recorded_at=datetime.now(timezone.utc).isoformat())
        V.write_json(results / "result.json", outcome)
        rows = [V.sha256(path.read_bytes()) + "  " + path.relative_to(results).as_posix()
                for path in sorted(results.rglob("*")) if path.is_file() and path.name != "SHA256SUMS"]
        (results / "SHA256SUMS").write_text("\n".join(rows) + "\n")
        print(json.dumps(outcome, sort_keys=True))
    return 0 if outcome[checked_key] else 1


if __name__ == "__main__":
    sys.exit(main())
