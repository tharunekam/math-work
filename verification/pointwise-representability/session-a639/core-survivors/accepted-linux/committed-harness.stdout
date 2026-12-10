#!/usr/bin/env python3
"""Verify the exact Sun core-survivor assembly and its complete source closure.

Research helper verification only. Compile every exact source, check the three
unconditional public contracts, audit all public theorem types/axioms, then
replay the final contract's whole imported environment with official Lean's
fresh kernel. The kernel is not an external implementation.
"""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time
import traceback

SESSION = "sess-20261210-0037-a639"
PACKET = "verification/pointwise-representability/session-a639/core-survivors"
HARNESS = PACKET + "/runner.py"
REQUEST = PACKET + "/request.json"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
MANIFEST_SHA256 = "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
RELEASE_SHA256 = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = ["-j1", "-DwarningAsError=true", "-DElab.async=false",
         "-DmaxHeartbeats=4000000", "-DmaxRecDepth=4096", "--json"]
STRICT_BINDERS = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
IDENT = r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"
MODULES = [
    ("lemmas/SunDigitPeelingA639.lean", "lemmas.SunDigitPeelingA639", "SunDigitPeelingA639"),
    ("lemmas/SunDigitPeelingCompositionA639.lean", "lemmas.SunDigitPeelingCompositionA639", "SunDigitPeelingCompositionA639"),
    ("lemmas/SunCoreCapacityA639.lean", "lemmas.SunCoreCapacityA639", "SunCoreCapacityA639"),
    ("lemmas/SunPeelingCertificateA639.lean", "lemmas.SunPeelingCertificateA639", "SunPeelingCertificateA639"),
    (PACKET + "/wrappers/SunPeelingCertificateA639.lean", "SunPeelingCertificateA639", ""),
    ("lemmas/SunCoreAxesA62e.lean", "SunCoreAxesA62e", "SunCoreAxesA62e"),
    ("lemmas/SunCoreCRTA62e.lean", "SunCoreCRTA62e", "SunCoreCRTA62e"),
    ("lemmas/SunCoreMixedCRTA62e.lean", "SunCoreMixedCRTA62e", "SunCoreCRTA62e"),
    ("lemmas/SunCoreLiftA62e.lean", "SunCoreLiftA62e", "SunCoreLiftA62e"),
    ("lemmas/SunCoreDataBridgeA62e.lean", "SunCoreDataBridgeA62e", "SunCoreDataBridgeA62e"),
    ("lemmas/SunCoreSurvivorsA639.lean", "lemmas.SunCoreSurvivorsA639", "SunCoreSurvivorsA639"),
]
CONTRACT_MODULE = "SunCoreSurvivorsA639Contract"
CONTRACT = """import lemmas.SunCoreSurvivorsA639

/-!
# Exact unconditional contracts required from the Sun core assembly
-/

namespace SunCoreSurvivorsA639Contract

/-- The natural residues do not repeat. -/
theorem seeds_nodup (forbidden : Nat → Nat) :
    (SunCoreSurvivorsA639.coreSeeds forbidden).Nodup :=
  SunCoreSurvivorsA639.coreSeeds_nodup forbidden

/-- Every forbidden assignment leaves at least 735 distinct seeds. -/
theorem seeds_length_lower (forbidden : Nat → Nat) :
    735 ≤ (SunCoreSurvivorsA639.coreSeeds forbidden).length :=
  SunCoreSurvivorsA639.coreSeeds_length_lower forbidden

/-- Every returned natural residue is bounded and avoids every original row. -/
theorem seeds_safe (forbidden : Nat → Nat) (b : Nat)
    (hb : b ∈ SunCoreSurvivorsA639.coreSeeds forbidden) :
    b < 2027025 ∧
      ∀ row ∈ SunPeelingCertificateA639.coreRows,
        b % row.2 ≠ forbidden row.1 % row.2 :=
  SunCoreSurvivorsA639.coreSeeds_safe forbidden b hb

end SunCoreSurvivorsA639Contract
"""
CONTRACT_NAMES = [CONTRACT_MODULE + "." + n for n in
                  ("seeds_nodup", "seeds_length_lower", "seeds_safe")]

def require(condition, message):
    if not condition:
        raise ValueError(message)

def sha256(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def strip_comments_strings(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth, i = depth + 1, i + 2
            elif text.startswith("-/", i):
                depth, i = depth - 1, i + 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
            out.append(" ")
        elif text.startswith("/-", i):
            depth, i = 1, i + 2
            out.append(" ")
        elif text[i] == '"':
            i, closed = i + 1, False
            while i < len(text):
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    i, closed = i + 1, True
                    break
                else:
                    if text[i] == "\n":
                        out.append("\n")
                    i += 1
            require(closed, "unterminated source string")
            out.append(" ")
        else:
            out.append(text[i])
            i += 1
    require(depth == 0, "unterminated source comment")
    return "".join(out)

def census(raw, namespace):
    code = strip_comments_strings(raw.decode("utf-8"))
    forbidden = (r"\b(?:sorry|admit|axiom|unsafe|partial|native_decide|run_tac|"
                 r"implemented_by|initialize|elab|macro|syntax|extern|skipKernelTC|"
                 r"trustCompiler)\b|#\s*(?:eval|exec)")
    require(not re.search(forbidden, code), "prohibited declaration or proof bypass")
    require(not re.search(r"\bset_option\s+(?:warningAsError|Elab\.async|"
                          r"autoImplicit|relaxedAutoImplicit)\b", code),
            "source overrides a strict compiler flag")
    stack, public, private = [], [], []
    for line in code.splitlines():
        text = line.strip()
        # A module's public section is a visibility command, not a nested scope.
        if text in ("public section", "private section"):
            continue
        opening = re.fullmatch(r"namespace\s+(" + IDENT + r")", text)
        section = re.fullmatch(r"(?:noncomputable\s+)?section(?:\s+(" + IDENT + r"))?", text)
        ending = re.fullmatch(r"end(?:\s+(" + IDENT + r"))?", text)
        if opening:
            stack.append(("namespace", opening[1]))
        elif section:
            stack.append(("section", section[1] or ""))
        elif ending:
            require(stack, "unmatched namespace/section end")
            _, label = stack.pop()
            require(not ending[1] or ending[1] == label, "mismatched scope end")
        else:
            declaration = re.match(r"(?:@\[[^\]]*\]\s*)*"
                                   r"(?:(public|protected|private)\s+)?"
                                   r"(?:theorem|lemma)\s+(" + IDENT + r")\b", text)
            if declaration:
                prefix = ".".join(label for kind, label in stack if kind == "namespace")
                name = prefix + "." + declaration[2] if prefix else declaration[2]
                require(namespace and name.startswith(namespace + "."), "unexpected theorem namespace")
                (private if declaration[1] == "private" else public).append(name)
    require(not stack, "unclosed namespace/section")
    require(len(public) == len(set(public)) and len(private) == len(set(private)),
            "duplicate theorem name")
    require(len(public) + len(private) == len(re.findall(r"\b(?:theorem|lemma)\b", code)),
            "unsupported theorem declaration syntax")
    return code, public, private

def imports_of(code):
    imports, statements = [], 0
    for match in re.finditer(r"(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+([^\n]+)", code):
        statements += 1
        words = match[1].split()
        if words and words[0] == "all":
            words = words[1:]
        require(words, "empty import")
        require(all(re.fullmatch(IDENT, word) for word in words), "unsupported import syntax")
        imports.extend(words)
    require(statements == len(re.findall(r"\bimport\b", code)), "unparsed import declaration")
    return imports

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("checkout", "formal", "lean-root", "results"):
        parser.add_argument("--" + flag, required=True, type=Path)
    args = parser.parse_args()
    checkout, formal, lean_root, results = [
        p.resolve() for p in (args.checkout, args.formal, args.lean_root, args.results)]
    results.mkdir(parents=True, exist_ok=True)
    project = results / "project"
    project.mkdir()
    lean, checker = lean_root / "bin/lean", lean_root / "bin/leanchecker"
    require(lean.is_file() and checker.is_file(), "exact Lean executables absent")
    # Invoked through lake env from the pinned Formal Conjectures checkout.
    libraries = [str((formal / p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    require(libraries, "pinned Mathlib search path absent")
    environment = dict(os.environ, LEAN_PATH=os.pathsep.join([str(project), *libraries]),
                       LEAN_NUM_THREADS="2")
    environment["PATH"] = str(lean_root / "bin") + os.pathsep + environment.get("PATH", "")
    environment.pop("LEAN_SYSROOT", None)
    receipt = {
        "kind": "sun_actual_core_survivors_source_closure",
        "session": SESSION, "state": "incomplete", "started_utc": now(),
        "official_checker_run": False, "registered_problem_solved": False,
        "external_verifier": False,
        "replay_scope": "One full fresh replay of the final contract module, including its complete imported environment and all eleven staged source modules.",
        "harness_sha256": sha256(Path(__file__).read_bytes()),
        "run_url": "https://github.com/" + os.environ.get("GITHUB_REPOSITORY", "")
                   + "/actions/runs/" + os.environ.get("GITHUB_RUN_ID", ""),
        "commands": [], "sources": [], "named_axioms": {},
        "compiler_flags": FLAGS, "assembly_additional_flags": STRICT_BINDERS,
        "lean_path": environment["LEAN_PATH"],
    }

    def checkpoint():
        (results / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")

    def run(argv, cwd, label, timeout=1200):
        command, start = [str(x) for x in argv], time.monotonic()
        try:
            proc = subprocess.run(command, cwd=cwd, env=environment, stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE, timeout=timeout)
            rc, out, err = proc.returncode, proc.stdout, proc.stderr
        except subprocess.TimeoutExpired as error:
            rc, out, err = 124, error.stdout or b"", error.stderr or b""
        (results / (label + ".stdout")).write_bytes(out)
        (results / (label + ".stderr")).write_bytes(err)
        receipt["commands"].append({
            "command": command, "cwd": str(cwd), "exit_code": rc,
            "seconds": round(time.monotonic() - start, 3),
            "stdout": label + ".stdout", "stderr": label + ".stderr",
            "stdout_sha256": sha256(out), "stderr_sha256": sha256(err),
        })
        checkpoint()
        print(label + ": exit " + str(rc), flush=True)
        if rc:
            print(out.decode(errors="replace")[-24000:], flush=True)
            print(err.decode(errors="replace")[-24000:], flush=True)
        require(rc == 0, label + " failed; exact raw logs retained")
        return out

    def compile_file(path, label, extra=()):
        obj = project / Path(path).with_suffix(".olean")
        out = run([lean, *FLAGS, *extra, "--root=.", "-o", obj, path], project, label)
        messages = [json.loads(line) for line in out.decode().splitlines() if line.strip()]
        require(all(m.get("severity") == "information" for m in messages),
                "strict compiler emitted a noninformational diagnostic")
        require(obj.is_file(), "compiler did not produce expected object")
        return messages

    try:
        commit = run(["git", "rev-parse", "HEAD"], checkout, "source-commit").decode().strip()
        require(not os.environ.get("GITHUB_SHA") or commit == os.environ["GITHUB_SHA"],
                "checkout differs from triggering source commit")
        receipt["source_commit"] = commit
        receipt["source_tree"] = run(["git", "rev-parse", "HEAD^{tree}"], checkout, "source-tree").decode().strip()
        raw_harness = run(["git", "show", commit + ":" + HARNESS], checkout, "committed-harness")
        require(raw_harness == Path(__file__).read_bytes(), "executed harness differs from committed bytes")
        receipt["harness_git_blob"] = git_blob(raw_harness)
        raw_request = run(["git", "show", commit + ":" + REQUEST], checkout, "committed-request")
        require(raw_request == (checkout / REQUEST).read_bytes(), "request differs from committed bytes")
        (results / "request.json").write_bytes(raw_request)
        request = json.loads(raw_request)
        require(request.get("session") == SESSION and request.get("registered_problem_solved") is False,
                "wrong request scope")
        require(request.get("formal") == FORMAL and request.get("mathlib") == MATHLIB,
                "request runtime differs")
        requested = request.get("sources")
        require(isinstance(requested, list) and len(requested) == len(MODULES), "exact eleven-source manifest required")
        version = run([lean, "--version"], project, "lean-version").decode().strip()
        require("version 4.33.1," in version and LEAN_COMMIT in version, "wrong Lean release")
        receipt["runtime"] = {
            "lean_version": version, "lean_release_sha256": RELEASE_SHA256,
            "lean_binary_sha256": sha256(lean.read_bytes()),
            "leanchecker_binary_sha256": sha256(checker.read_bytes()),
        }
        require(run(["git", "rev-parse", "HEAD"], formal, "formal-commit").decode().strip() == FORMAL,
                "Formal Conjectures commit differs")
        manifest = (formal / "lake-manifest.json").read_bytes()
        require(sha256(manifest) == MANIFEST_SHA256, "package manifest differs")
        pins = {}
        for package in json.loads(manifest)["packages"]:
            name, revision = package["name"], package["rev"]
            head = run(["git", "rev-parse", "HEAD"], formal / ".lake/packages" / name,
                       "package-" + name).decode().strip()
            require(head == revision, "package revision differs: " + name)
            pins[name] = head
        require(pins.get("mathlib") == MATHLIB, "Mathlib commit differs")
        receipt["runtime"].update(formal=FORMAL, mathlib=MATHLIB, package_pins=pins,
                                  manifest_sha256=sha256(manifest))
        previous, all_names, objects = set(), [], {}
        for i, (item, expected) in enumerate(zip(requested, MODULES), 1):
            source, module, namespace = expected
            require((item.get("path"), item.get("module"), item.get("namespace")) == expected,
                    "source order or identity differs")
            raw = (checkout / source).read_bytes()
            require(raw == run(["git", "show", commit + ":" + source], checkout,
                               "committed-source-" + str(i)), "source differs from committed bytes")
            require(git_blob(raw) == item.get("git_blob") and sha256(raw) == item.get("sha256"),
                    "exact source hash mismatch: " + source)
            code, public, private = census(raw, namespace)
            require(public == item.get("public_theorems") and private == item.get("private_theorems"),
                    "public/private theorem census differs: " + source)
            if not namespace:
                require(not re.search(r"\b(?:def|abbrev|opaque|constant|inductive|structure|class|instance)\b", code),
                        "compatibility wrapper must contain no declarations")
            imports = imports_of(code)
            require(imports == item.get("imports"), "exact imports differ: " + source)
            require(imports and all(n in ("Init", "Std", "Lean", "Mathlib")
                     or n.startswith(("Init.", "Std.", "Lean.", "Mathlib."))
                     or n in previous for n in imports), "unbuilt or unapproved import")
            destination = project / (module.replace(".", "/") + ".lean")
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(raw)
            binding = dict(item, bytes=len(raw), imports=imports,
                           staged_path=destination.relative_to(project).as_posix(), state="staged")
            receipt["sources"].append(binding)
            compile_file(binding["staged_path"], "compile-" + str(i),
                         STRICT_BINDERS if module == "lemmas.SunCoreSurvivorsA639" else ())
            emitted = {p.relative_to(project).as_posix(): sha256(p.read_bytes())
                       for p in sorted(destination.parent.glob(destination.stem + ".olean*")) if p.is_file()}
            require(destination.with_suffix(".olean").relative_to(project).as_posix() in emitted,
                    "main compiler object absent")
            binding.update(compile="passed", objects=emitted, state="compiled")
            objects.update(emitted)
            previous.add(module)
            all_names.extend(public)
            checkpoint()
        require(len(all_names) == len(set(all_names)), "duplicate public theorem across staged modules")
        graph = {s["module"]: s["imports"] for s in receipt["sources"]}
        reachable, pending = set(), ["lemmas.SunCoreSurvivorsA639"]
        while pending:
            module = pending.pop()
            if module in reachable or module not in graph:
                continue
            reachable.add(module)
            pending.extend(graph[module])
        require(reachable == set(graph), "staged source outside the final fresh-replay closure")
        receipt["reachable_source_modules"] = sorted(reachable)
        contract_path = project / (CONTRACT_MODULE + ".lean")
        contract_path.write_text(CONTRACT)
        require(sha256(contract_path.read_bytes()) == request.get("contract_sha256"),
                "exact contract source differs")
        compile_file(contract_path.name, "exact-contract-compile", STRICT_BINDERS)
        contract_object = contract_path.with_suffix(".olean")
        contract_hash = sha256(contract_object.read_bytes())
        receipt["contract"] = {"module": CONTRACT_MODULE, "source_sha256": sha256(contract_path.read_bytes()),
                               "olean_sha256": contract_hash,
                               "theorems": CONTRACT_NAMES, "state": "compiled"}
        audit_names = all_names + CONTRACT_NAMES
        require(audit_names == request.get("audit_names"), "complete ordered public audit manifest differs")
        lines = ["prelude", "import " + CONTRACT_MODULE, "", "/-!",
                 "# Named type and axiom reports for the actual Sun core seeds and dependencies", "-/", ""]
        expected = {}
        for name in audit_names:
            lines.append("#check @_root_." + name)
            type_line = len(lines)
            lines.append("#print axioms _root_." + name)
            expected[len(lines)] = (name, type_line)
        audit_path = project / "SunCoreSurvivorsA639Audit.lean"
        audit_path.write_text("\n".join(lines) + "\n")
        messages = compile_file(audit_path.name, "named-theorem-audit", STRICT_BINDERS)
        infos = {}
        for message in messages:
            require(message.get("severity") == "information"
                    and Path(message.get("fileName", "")).name == audit_path.name
                    and message.get("pos", {}).get("column") == 0,
                    "unexpected named audit diagnostic")
            infos.setdefault(message["pos"]["line"], []).append(message["data"])
        require(len(messages) == 2 * len(audit_names), "unexpected number of named audit messages")
        for line, (name, type_line) in expected.items():
            require(len(infos.get(line, [])) == 1 and len(infos.get(type_line, [])) == 1,
                    "missing or duplicated exact-line theorem audit")
            report, type_report = infos[line][0].strip(), infos[type_line][0]
            normalized_type_name = type_report.split(" :", 1)[0].lstrip("@")
            require(normalized_type_name == name, "type report names the wrong declaration")
            if report == "'" + name + "' does not depend on any axioms":
                axioms = set()
            else:
                match = re.fullmatch(re.escape("'" + name + "'") + r" depends on axioms:\s*\[([^\]]*)\]", report)
                require(match, "unrecognized raw axiom report")
                axioms = {part.strip() for part in match[1].split(",") if part.strip()}
            require(axioms <= ALLOWED_AXIOMS, "unapproved axiom in " + name)
            receipt["named_axioms"][name] = {"axioms": sorted(axioms), "report": report, "type": type_report}
        receipt["audit_names"] = audit_names
        checkpoint()
        fresh = run([checker, "--fresh", "--verbose", CONTRACT_MODULE], project,
                    "complete-closure-fresh-kernel", timeout=1800)
        require("replaying " + CONTRACT_MODULE + " with --fresh" in fresh.decode(),
                "fresh replay did not identify the exact contract module")
        for binding in receipt["sources"]:
            require(sha256((project / binding["staged_path"]).read_bytes()) == binding["sha256"],
                    "source changed during verification")
            for path, digest in binding["objects"].items():
                require(sha256((project / path).read_bytes()) == digest, "object changed during verification")
            binding["state"] = "accepted_in_fresh_contract_closure"
        require(sha256(contract_path.read_bytes()) == request["contract_sha256"] and
                sha256(contract_object.read_bytes()) == contract_hash, "contract changed during verification")
        receipt["contract"]["state"] = "accepted"
        receipt["compiled_objects"] = {
            p.relative_to(project).as_posix(): sha256(p.read_bytes())
            for p in sorted(project.rglob("*")) if p.is_file()
            and (".olean" in p.name or p.suffix in (".ilean", ".ir"))
        }
        receipt["state"] = "accepted"
        print("SUN_ACTUAL_CORE_SURVIVORS_ACCEPTED " + json.dumps(
            {"source_commit": commit, "public_theorems": len(all_names), "exact_contracts": 3,
             "minimum_distinct_seeds": 735, "period": 2027025, "registered_problem_solved": False}),
             flush=True)
    except Exception as error:
        receipt["state"] = "failed"
        receipt["failure"] = {"type": type(error).__name__, "message": str(error)}
        (results / "failure.txt").write_text(traceback.format_exc())
        raise
    finally:
        receipt["finished_utc"] = now()
        checkpoint()
        print("SUN_ACTUAL_CORE_SURVIVORS_RECEIPT " + json.dumps(receipt, separators=(",", ":")), flush=True)

if __name__ == "__main__":
    main()
