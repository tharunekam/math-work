#!/usr/bin/env python3
"""Verify the original numerical windows and obstruction bounds and its complete source closure.

Research helper verification only. Compile every exact source, check the four
independent public contracts, audit all public theorem types/axioms, then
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
PACKET = "verification/pointwise-representability/session-a639/shifted-supply/numerical"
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
SOURCE_CHECKPOINT = "3df21a1730dba373967872766b35877221d475f0"
REQUEST_SHA256 = "1924fd2e1d2407b7951817e5d4cd0155e66c345c129c620b283d7638c6fbb440"
MODULES = [
    ("lemmas/SunDigitPeelingA639.lean", "lemmas.SunDigitPeelingA639", "SunDigitPeelingA639"),
    ("lemmas/SunDigitPeelingCompositionA639.lean", "lemmas.SunDigitPeelingCompositionA639", "SunDigitPeelingCompositionA639"),
    ("lemmas/SunCoreCapacityA639.lean", "lemmas.SunCoreCapacityA639", "SunCoreCapacityA639"),
    ("lemmas/SunPeelingCertificateA639.lean", "lemmas.SunPeelingCertificateA639", "SunPeelingCertificateA639"),
    ("verification/pointwise-representability/session-a639/core-survivors/wrappers/SunPeelingCertificateA639.lean", "SunPeelingCertificateA639", ""),
    ("lemmas/SunCoreAxesA62e.lean", "SunCoreAxesA62e", "SunCoreAxesA62e"),
    ("lemmas/SunCoreCRTA62e.lean", "SunCoreCRTA62e", "SunCoreCRTA62e"),
    ("lemmas/SunCoreMixedCRTA62e.lean", "SunCoreMixedCRTA62e", "SunCoreCRTA62e"),
    ("lemmas/SunCoreLiftA62e.lean", "SunCoreLiftA62e", "SunCoreLiftA62e"),
    ("lemmas/SunCoreDataBridgeA62e.lean", "SunCoreDataBridgeA62e", "SunCoreDataBridgeA62e"),
    ("lemmas/SunCoreSurvivorsA639.lean", "lemmas.SunCoreSurvivorsA639", "SunCoreSurvivorsA639"),
    ("lemmas/SunPeelingIteration87e9.lean", "lemmas.SunPeelingIteration87e9", "SunPeelingIteration87e9"),
    ("lemmas/SunPeelingSchedule87e9.lean", "lemmas.SunPeelingSchedule87e9", "SunPeelingSchedule87e9"),
    ("lemmas/SunDigitDecoderA62e.lean", "SunDigitDecoderA62e", "SunDigitDecoderA62e"),
    ("lemmas/SunDigitDecoderConcreteA62e.lean", "SunDigitDecoderConcreteA62e", "SunDigitDecoderConcreteA62e"),
    ("verification/pointwise-representability/session-a62e/arithmetic-accepted/SunDigitArithmeticGuardsA62e.lean", "SunDigitArithmeticGuardsA62e", "SunDigitArithmeticDataA62e"),
    ("verification/pointwise-representability/session-a62e/arithmetic-accepted/SunDigitArithmeticStatesA62e.lean", "SunDigitArithmeticStatesA62e", "SunDigitArithmeticDataA62e"),
    ("verification/pointwise-representability/session-a62e/arithmetic-accepted/SunDigitArithmeticBlock00A62e.lean", "SunDigitArithmeticBlock00A62e", "SunDigitArithmeticDataA62e"),
    ("verification/pointwise-representability/session-a62e/arithmetic-accepted/SunDigitArithmeticBlock05A62e.lean", "SunDigitArithmeticBlock05A62e", "SunDigitArithmeticDataA62e"),
    ("verification/pointwise-representability/session-a62e/arithmetic-accepted/SunDigitArithmeticBlock10A62e.lean", "SunDigitArithmeticBlock10A62e", "SunDigitArithmeticDataA62e"),
    ("verification/pointwise-representability/session-a62e/arithmetic-accepted/SunDigitArithmeticBlock15A62e.lean", "SunDigitArithmeticBlock15A62e", "SunDigitArithmeticDataA62e"),
    ("verification/pointwise-representability/session-a62e/arithmetic-accepted/SunDigitArithmeticBlock20A62e.lean", "SunDigitArithmeticBlock20A62e", "SunDigitArithmeticDataA62e"),
    ("verification/pointwise-representability/session-a62e/arithmetic-accepted/SunDigitArithmeticBlock25A62e.lean", "SunDigitArithmeticBlock25A62e", "SunDigitArithmeticDataA62e"),
    ("verification/pointwise-representability/session-a62e/arithmetic-accepted/SunDigitArithmeticDataA62e.lean", "SunDigitArithmeticDataA62e", "SunDigitArithmeticDataA62e"),
    ("lemmas/SunPeelingIntegration87e9.lean", "lemmas.SunPeelingIntegration87e9", "SunPeelingIntegration87e9"),
    ("lemmas/SunDigitArithmeticA62e.lean", "SunDigitArithmeticA62e", "SunDigitArithmeticA62e"),
    ("lemmas/SunPrimeOrderData062e.lean", "lemmas.SunPrimeOrderData062e", "SunPrimeOrderData062e"),
    ("lemmas/SunPrimeTableTransportA639.lean", "lemmas.SunPrimeTableTransportA639", "SunPrimeTableTransportA639"),
    ("lemmas/SunPrimeOrder062e.lean", "lemmas.SunPrimeOrder062e", "SunPrimeOrder062e"),
    ("lemmas/SunPrimeOrderBridge062e.lean", "lemmas.SunPrimeOrderBridge062e", "SunPrimeOrderBridge062e"),
    ("lemmas/SunPrimeOrderApplication062e.lean", "lemmas.SunPrimeOrderApplication062e", "SunPrimeOrderApplication062e"),
    ("lemmas/SunThreeColumnsA639.lean", "lemmas.SunThreeColumnsA639", "SunThreeColumnsA639"),
    ("lemmas/SunColumnResidualsA639.lean", "lemmas.SunColumnResidualsA639", "SunColumnResidualsA639"),
    ("lemmas/SunFinitePrimeResidualsA639.lean", "lemmas.SunFinitePrimeResidualsA639", "SunFinitePrimeResidualsA639"),
    ("lemmas/SunFullPeriodA639.lean", "lemmas.SunFullPeriodA639", "SunFullPeriodA639"),
    ("lemmas/SunSieveCapacity.lean", "lemmas.SunSieveCapacity", "SunSieveWindows"),
    ("lemmas/SunSieveWindows.lean", "lemmas.SunSieveWindows", "SunSieveWindows"),
    ("lemmas/SunParitySieveCell.lean", "lemmas.SunParitySieveCell", "SunParitySieve"),
    ("lemmas/PrimitiveOrderStep.lean", "lemmas.PrimitiveOrderStep", "PrimitiveSelector"),
    ("lemmas/SunGlobalOffsetInjection.lean", "lemmas.SunGlobalOffsetInjection", "SunOffsetInjection"),
    ("lemmas/SunParitySieveCount.lean", "lemmas.SunParitySieveCount", "SunParitySieve"),
    ("lemmas/SunRepeatedPeriodsA62e.lean", "lemmas.SunRepeatedPeriodsA62e", "SunRepeatedPeriodsA62e"),
    ("lemmas/SunWideColumnsA62e.lean", "lemmas.SunWideColumnsA62e", "SunWideColumnsA62e"),
    ("lemmas/SunShiftedSupplyA639.lean", "lemmas.SunShiftedSupplyA639", "SunShiftedSupplyA639"),
    ("lemmas/SunPrimitiveObstructions.lean", "lemmas.SunPrimitiveObstructions", "SunPrimitiveObstructions"),
    ("lemmas/SunSharpResidualA639.lean", "lemmas.SunSharpResidualA639", "SunSharpResidualA639"),
    ("lemmas/SunSuppliedWindowsA639.lean", "lemmas.SunSuppliedWindowsA639", "SunSuppliedWindowsA639"),
]
CONTRACT_MODULE = "SunSuppliedWindowsA639Contract"
CONTRACT = """import lemmas.SunSuppliedWindowsA639

/-!
# Independent statements for the full numerical windows
-/

namespace SunSuppliedWindowsA639Contract

open SunPeelingCertificateA639 (period survivorLowerBound)

private def Entry (n t J a c r : ℕ) : Prop :=
  0 < r ∧ r % 4 = 1 ∧ (¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r)) ∧
    (∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 9239 → p % 4 = 3 → ¬ p ∣ r) ∧
    ∃ b d : ℕ, t + 1 ≤ b ∧ b ≤ (period + 1) * t ∧ d < 9 * J ∧
      n = r + 4 ^ a * 9 ^ b + 4 ^ c * 25 ^ d

private def OddInert (p r : ℕ) : Prop :=
  p ∈ r.primeFactors ∧ p % 4 = 3 ∧ ¬ Even (padicValNat p r)

/-- Original numerical count transferred to the semantic table. -/
theorem counted (f : ℕ → ℕ) :
    ∃ xs : List ℕ, xs.Nodup ∧ survivorLowerBound ≤ xs.length ∧
      ∀ x ∈ xs, x < period ∧ ∀ u ∈ SunPrimeOrderData062e.rows,
        x % u.2 ≠ f u.1 % u.2 :=
  SunSuppliedWindowsA639.counted f

/-- The threefold count with all numerical inputs discharged. -/
theorem triple {n t : ℕ} (ht : 1 ≤ t) (h4 : ¬ 4 ∣ n)
    (hs : 8 * 9 ^ ((period + 1) * t) < n) :
    ∃ a c : ℕ, a ≤ 1 ∧ c ≤ 1 ∧ ∃ rs : Finset ℕ,
      rs.card = t * ((3 * t) * ((if n % 3 = 1 then 2 else 9) * survivorLowerBound)) ∧
      ∀ r ∈ rs, Entry n t (3 * t) a c r :=
  SunSuppliedWindowsA639.triple ht h4 hs

/-- The exact numerical count after trimming. -/
theorem wide {n t : ℕ} (ht : 1 ≤ t) (h4 : ¬ 4 ∣ n)
    (hs : 8 * 9 ^ ((period + 1) * t) < n) :
    ∃ a c : ℕ, a ≤ 1 ∧ c ≤ 1 ∧ ∃ rs : Finset ℕ,
      rs.card = (16 * (((period + 1) * t) / 211)) *
        ((if n % 3 = 1 then 2 else 9) * (t * survivorLowerBound - (676 - t))) ∧
      ∀ r ∈ rs, Entry n t (16 * (((period + 1) * t) / 211)) a c r :=
  SunSuppliedWindowsA639.wide ht h4 hs

/-- Distinct screened residuals for any failure of the original representation. -/
theorem many_obstructions {n t : ℕ} (ht : 1 ≤ t) (h4 : ¬ 4 ∣ n)
    (hs : 8 * 9 ^ ((period + 1) * t) < n)
    (bad : ¬ ∃ a b c d x y : ℕ,
      n = (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + y ^ 2) :
    ∃ a c : ℕ, a ≤ 1 ∧ c ≤ 1 ∧ ∃ rs : Finset ℕ,
      rs.card = (16 * (((period + 1) * t) / 211)) *
        ((if n % 3 = 1 then 2 else 9) * (t * survivorLowerBound - (676 - t))) ∧
      ∀ r ∈ rs, Entry n t (16 * (((period + 1) * t) / 211)) a c r ∧
        86434013 ≤ r ∧ ∃ p q : ℕ, 9283 ≤ p ∧ p < q ∧ 9311 ≤ q ∧
          OddInert p r ∧ OddInert q r ∧ p * q ∣ r :=
  SunSuppliedWindowsA639.many_obstructions ht h4 hs bad

end SunSuppliedWindowsA639Contract
"""
CONTRACT_NAMES = [CONTRACT_MODULE + "." + n for n in ("counted", "triple", "wide", "many_obstructions")]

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
        "kind": "sun_supplied_windows",
        "session": SESSION, "state": "incomplete", "started_utc": now(),
        "official_checker_run": False, "registered_problem_solved": False,
        "external_verifier": False,
        "replay_scope": "One full fresh replay of the final contract module, including its complete imported environment and all 47 staged source modules.",
        "harness_sha256": sha256(Path(__file__).read_bytes()),
        "run_url": "https://github.com/" + os.environ.get("GITHUB_REPOSITORY", "")
                   + "/actions/runs/" + os.environ.get("GITHUB_RUN_ID", ""),
        "commands": [], "sources": [], "named_axioms": {},
        "compiler_flags": FLAGS, "windows_additional_flags": STRICT_BINDERS,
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
        require(sha256(raw_request) == REQUEST_SHA256, "exact source request changed")
        request = json.loads(raw_request)
        require(request.get("source_checkpoint") == SOURCE_CHECKPOINT, "source checkpoint differs")
        receipt.update(source_checkpoint=SOURCE_CHECKPOINT, request_sha256=REQUEST_SHA256)
        require(request.get("session") == SESSION and request.get("registered_problem_solved") is False,
                "wrong request scope")
        require(request.get("formal") == FORMAL and request.get("mathlib") == MATHLIB,
                "request runtime differs")
        requested = request.get("sources")
        require(isinstance(requested, list) and len(requested) == len(MODULES), "exact 47-source manifest required")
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
        inline_reports = {}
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
            strict = module in {"lemmas.SunThreeColumnsA639", "lemmas.SunShiftedSupplyA639",
                                "lemmas.SunPrimeTableTransportA639", "lemmas.SunColumnResidualsA639",
                                "lemmas.SunFinitePrimeResidualsA639", "lemmas.SunCoreSurvivorsA639",
                                "lemmas.SunFullPeriodA639", "lemmas.SunSharpResidualA639",
                                "lemmas.SunSuppliedWindowsA639"}
            notes = compile_file(binding["staged_path"], "compile-" + str(i),
                                 STRICT_BINDERS if strict else ())
            declared = {j: t.split()[-1] for j, t in enumerate(raw.decode().splitlines(), 1)
                        if t.startswith("#print axioms ")}
            expected = {
                "lemmas.SunPrimeOrder062e": (118, 7),
                "lemmas.SunPrimeOrderBridge062e": (163, 7),
                "lemmas.SunPrimeOrderApplication062e": (82, 4),
                "lemmas.SunSieveCapacity": (106, 1),
                "lemmas.SunSieveWindows": (73, 2),
                "lemmas.SunGlobalOffsetInjection": (98, 3),
            }
            start, count = expected.get(module, (0, 0))
            require(list(declared) == list(range(start, start+count)) and len(notes)==count,
                    "unexpected inline report location or count")
            qualified = {j: n if "." in n else namespace + "." + n for j,n in declared.items()}
            targets = list(public) if count else []
            if module == "lemmas.SunSieveWindows":
                targets.insert(0, "SunSieveWindows.escape_window")
            require(list(qualified.values()) == targets, "unexpected inline declaration order")
            seen_lines = set()
            for note in notes:
                line = note["pos"]["line"]
                require(line in declared and line not in seen_lines and note["pos"]["column"] == 0
                        and note["fileName"] == binding["staged_path"], "unexpected diagnostic position")
                seen_lines.add(line)
                name = qualified[line]
                report = " ".join(note["data"].split())
                if declared[line] != name and report.startswith("'" + declared[line] + "' "):
                    report = "'" + name + "'" + report[len(declared[line])+2:]
                inline_reports[module + ":" + str(line)] = {"name": name, "report": report}
            checkpoint()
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
        reachable, pending = set(), ["lemmas.SunSuppliedWindowsA639"]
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
        require(not compile_file(contract_path.name, "exact-contract-compile", STRICT_BINDERS),
                "unexpected contract diagnostic")
        contract_object = contract_path.with_suffix(".olean")
        contract_hash = sha256(contract_object.read_bytes())
        receipt["contract"] = {"module": CONTRACT_MODULE, "source_sha256": sha256(contract_path.read_bytes()),
                               "olean_sha256": contract_hash,
                               "theorems": CONTRACT_NAMES, "state": "compiled"}
        audit_names = all_names + CONTRACT_NAMES
        require(len(audit_names) == len(set(audit_names)) == 322 and audit_names == request.get("audit_names"),
                "complete ordered public audit manifest differs")
        lines = ["prelude", "import " + CONTRACT_MODULE, "", "/-!",
                 "# Named type and axiom reports for translated Sun windows", "-/", ""]
        expected = {}
        for name in audit_names:
            lines.append("#check @_root_." + name)
            type_line = len(lines)
            lines.append("#print axioms _root_." + name)
            expected[len(lines)] = (name, type_line)
        audit_path = project / "SunSuppliedWindowsA639Audit.lean"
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
        require(len(inline_reports) == 24 and
                len(set(entry["name"] for entry in inline_reports.values())) == 23 and all(
            " ".join(receipt["named_axioms"][entry["name"]]["report"].split()) == entry["report"]
            for entry in inline_reports.values()), "inline and final axiom reports disagree")
        receipt["inline_reports"] = inline_reports
        receipt["audit_names"] = audit_names
        print("Verified 47 compiles, four contracts and 322 type and axiom pairs.", flush=True)
        checkpoint()
        fresh = run([checker, "--fresh", "--verbose", CONTRACT_MODULE], project,
                    "complete-closure-fresh-kernel", timeout=4500)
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
        print("SUN_SUPPLIED_WINDOWS_ACCEPTED " + json.dumps(
            {"source_commit": commit, "public_theorems": len(all_names), "exact_contracts": 4,
             "registered_problem_solved": False}),
             flush=True)
    except Exception as error:
        receipt["state"] = "failed"
        receipt["failure"] = {"type": type(error).__name__, "message": str(error)}
        (results / "failure.txt").write_text(traceback.format_exc())
        raise
    finally:
        receipt["finished_utc"] = now()
        checkpoint()
        print("SUN_SUPPLIED_WINDOWS_RECEIPT " + json.dumps(receipt, separators=(",", ":")), flush=True)

if __name__ == "__main__":
    main()
