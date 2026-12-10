#!/usr/bin/env python3
"""Research helper compile/replay; no registered-problem verdict is produced.

Lean 4.33.1 documents leanchecker -v MODULE as replay of new declarations into
the authentic imported environment. It uses Lean's own kernel in an independent
process, is not an external verifier, and does not replay all imported Mathlib.
"""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time
import traceback

SESSION = "sess-20261210-0100-a62e"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
OWNED = {"lemmas/SunCoreAxesA62e.lean": ("SunCoreAxesA62e", "SunCoreAxesA62e"),
         "lemmas/SunCoreCRTA62e.lean": ("SunCoreCRTA62e", "SunCoreCRTA62e")}
FLAGS = ["-j1", "-DElab.async=false", "-DwarningAsError=true", "-DautoImplicit=false",
         "-DrelaxedAutoImplicit=false", "-DmaxHeartbeats=4000000", "-DmaxRecDepth=4096"]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
IDENT = r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"

def require(condition, message):
    if not condition: raise ValueError(message)

def sha256(data): return hashlib.sha256(data).hexdigest()
def now(): return datetime.datetime.now(datetime.timezone.utc).isoformat()

def strip_comments_strings(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i): depth, i = depth + 1, i + 2
            elif text.startswith("-/", i): depth, i = depth - 1, i + 2
            else:
                if text[i] == "\n": out.append("\n")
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
                if text[i] == "\\": i += 2
                elif text[i] == '"':
                    i, closed = i + 1, True
                    break
                else:
                    if text[i] == "\n": out.append("\n")
                    i += 1
            require(closed, "unterminated string")
            out.append(" ")
        else:
            out.append(text[i]); i += 1
    require(depth == 0, "unterminated comment")
    return "".join(out)

def census(raw, namespace):
    code = strip_comments_strings(raw.decode("utf-8"))
    forbidden = r"\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by|initialize|elab|macro|syntax|extern|skipKernelTC|trustCompiler)\b|#\s*(?:eval|exec)"
    require(not re.search(forbidden, code), "prohibited declaration or proof bypass")
    require(not re.search(r"\bset_option\s+(?:warningAsError|Elab\.async|autoImplicit|relaxedAutoImplicit)\b", code), "source overrides strict compiler flags")
    stack, names = [], []
    for line in code.splitlines():
        text = line.strip()
        opening = re.fullmatch(r"namespace\s+(" + IDENT + r")", text)
        section = re.fullmatch(r"(?:noncomputable\s+)?section(?:\s+(" + IDENT + r"))?", text)
        ending = re.fullmatch(r"end(?:\s+(" + IDENT + r"))?", text)
        if opening: stack.append(("namespace", opening[1]))
        elif section: stack.append(("section", section[1] or ""))
        elif ending:
            require(stack, "unmatched namespace/section end")
            _, label = stack.pop()
            require(not ending[1] or ending[1] == label, "mismatched namespace/section end")
        else:
            declaration = re.match(r"(?:@\[[^\]]*\]\s*)*(?:(protected|private)\s+)?(?:theorem|lemma)\s+(" + IDENT + r")\b", text)
            if declaration:
                require(declaration[1] != "private", "private theorem needs a public auditable wrapper")
                prefix = ".".join(label for kind, label in stack if kind == "namespace")
                name = prefix + "." + declaration[2] if prefix else declaration[2]
                require(name.startswith(namespace + "."), "theorem outside owned namespace: " + name)
                names.append(name)
    require(not stack, "unclosed namespace/section")
    require(names and len(names) == len(set(names)), "theorem census must be nonempty and unique")
    require(len(names) == len(re.findall(r"\b(?:theorem|lemma)\b", code)), "unsupported theorem declaration syntax")
    return code, names

def validate(request):
    require(request.get("session_id") == SESSION and request.get("kind") == "research_helper_compile", "wrong session or receipt kind")
    require(request.get("registered_root") is False, "research helper request cannot claim registered root")
    require(request.get("formal_conjectures") == FORMAL and request.get("mathlib") == MATHLIB, "runtime pin mismatch")
    modules = request.get("modules")
    require(isinstance(modules, list) and 1 <= len(modules) <= 2, "supply one or two owned modules")
    seen = set()
    for item in modules:
        path = item.get("source")
        require(path in OWNED and path not in seen, "unowned or duplicate source")
        seen.add(path)
        module, namespace = OWNED[path]
        require(item.get("module") == module and item.get("namespace") == namespace, "module/namespace mismatch")
        require(re.fullmatch(r"[0-9a-f]{64}", item.get("sha256", "")), "exact source SHA256 required")
        names = item.get("theorems")
        require(isinstance(names, list) and names and len(names) == len(set(names)), "empty/duplicate theorem audit")
        require(all(isinstance(n, str) and re.fullmatch(IDENT, n) and n.startswith(namespace + ".") for n in names), "invalid theorem name")
    return modules

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("evidence", "formal", "results", "request"):
        parser.add_argument("--" + flag, type=Path, required=True)
    args = parser.parse_args()
    for flag in ("evidence", "formal", "results", "request"):
        setattr(args, flag, getattr(args, flag).resolve())
    out = args.results
    out.mkdir(parents=True, exist_ok=True)
    receipt = {"kind":"research_helper_compile", "registered_root":False, "official_checker_run":False,
        "external_verifier":False, "independent_process":True,
        "replay_scope":"All new safe declarations in each exact module; pinned imported environments remain trusted.",
        "session_id":SESSION, "state":"incomplete", "started_at":now(), "commands":[], "modules":[], "named_axioms":{},
        "harness_sha256":sha256(Path(__file__).read_bytes()), "run_id":os.environ.get("GITHUB_RUN_ID"), "run_attempt":os.environ.get("GITHUB_RUN_ATTEMPT")}
    def checkpoint():
        (out / "receipt.json").write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + "\n")
    environment, project = os.environ.copy(), out / "project"
    libraries = [str((Path.cwd() / p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    environment.update(LEAN_PATH=os.pathsep.join([str(project), *libraries]), LEAN_NUM_THREADS="2")
    def run(command, cwd, label, timeout=1200):
        command, started = [str(x) for x in command], time.monotonic()
        try:
            p = subprocess.run(command, cwd=cwd, env=environment, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout)
            status, stdout, stderr = p.returncode, p.stdout, p.stderr
        except subprocess.TimeoutExpired as error:
            status, stdout, stderr = 124, error.stdout or b"", error.stderr or b""
        (out / (label + ".stdout")).write_bytes(stdout)
        (out / (label + ".stderr")).write_bytes(stderr)
        (out / (label + ".exit")).write_text(str(status) + "\n")
        receipt["commands"].append({"argv":command, "cwd":str(cwd), "exit_code":status,
            "seconds":round(time.monotonic()-started,3), "stdout":label+".stdout", "stderr":label+".stderr",
            "stdout_sha256":sha256(stdout), "stderr_sha256":sha256(stderr)})
        checkpoint()
        print(label + ": exit " + str(status), flush=True)
        if status:
            print(stdout.decode(errors="replace")[-16000:], flush=True)
            print(stderr.decode(errors="replace")[-16000:], flush=True)
        require(status == 0, label + " failed; see native logs")
        return stdout
    def compile_module(path, module, label):
        obj = project / Path(path).with_suffix(".olean")
        stdout = run([lean, *FLAGS, "--root=.", "--json", "-o", obj, path], project, label+"-compile")
        messages = [json.loads(line) for line in stdout.decode().splitlines() if line.strip()]
        require(not any(m.get("severity") in ("error","warning") for m in messages), "strict compile emitted diagnostic")
        objects = {p.relative_to(project).as_posix():sha256(p.read_bytes()) for p in sorted(obj.parent.glob(obj.name+"*")) if p.is_file()}
        require(obj.relative_to(project).as_posix() in objects, "no compiler object")
        replay = run([checker, "-v", module], project, label+"-replay")
        require("replaying "+module in replay.decode().splitlines(), "replay did not identify exact module")
        require(all(sha256((project/p).read_bytes()) == h for p,h in objects.items()), "object changed during replay")
        return objects, messages
    try:
        request = json.loads(args.request.read_text())
        modules = validate(request)
        (out / "leanrequest.json").write_bytes(args.request.read_bytes())
        project.mkdir()
        lean, checker = shutil.which("lean"), shutil.which("leanchecker")
        require(lean and checker, "Lean and leanchecker required on PATH")
        version = run([lean,"--version"],args.formal,"lean-version").decode().strip()
        require("version 4.33.1" in version and LEAN_COMMIT in version, "wrong Lean build")
        receipt["runtime"] = {"lean_version":version,"formal_conjectures":FORMAL,"mathlib":MATHLIB,
            "lean_binary_sha256":sha256(Path(lean).read_bytes()),"leanchecker_binary_sha256":sha256(Path(checker).read_bytes()),
            "lean_archive_sha256":"890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"}
        commit = run(["git","rev-parse","HEAD"],args.evidence,"source-commit").decode().strip()
        require(commit == os.environ.get("GITHUB_SHA"), "checkout is not triggering commit")
        receipt["source_commit"] = commit
        require(run(["git","rev-parse","HEAD"],args.formal,"formal-commit").decode().strip() == FORMAL,"Formal Conjectures differs")
        manifest = (args.formal/"lake-manifest.json").read_bytes()
        require(sha256(manifest)=="c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9","manifest differs")
        pins = {}
        for p in json.loads(manifest)["packages"]:
            head = subprocess.check_output(["git","-C",str(args.formal/".lake/packages"/p["name"]),"rev-parse","HEAD"]).decode().strip()
            require(head == p["rev"],"dependency differs: "+p["name"]); pins[p["name"]] = head
        require(pins["mathlib"]==MATHLIB,"Mathlib differs")
        receipt["runtime"]["package_pins"],receipt["lean_path"],receipt["compiler_flags"] = pins,environment["LEAN_PATH"],FLAGS
        baseline = "import Mathlib\n\n/-!\n# Native Mathlib compiler and kernel replay baseline\n-/\n\nnamespace SunCoreA62eBaseline\n/-- A closed proposition used only to check the native verifier environment. -/\ntheorem truth : True := True.intro\nend SunCoreA62eBaseline\n"
        (project/"SunCoreA62eBaseline.lean").write_text(baseline)
        objects,_ = compile_module("SunCoreA62eBaseline.lean","SunCoreA62eBaseline","baseline")
        receipt["baseline"] = {"source_sha256":sha256(baseline.encode()),"objects":objects,"state":"accepted"}
        previous, passed, failures = set(), [], []
        for number,item in enumerate(modules,1):
            binding = dict(item); receipt["modules"].append(binding)
            try:
                raw = (args.evidence/item["source"]).read_bytes()
                committed = run(["git","show",commit+":"+item["source"]],args.evidence,"committed-source-"+str(number))
                require(raw==committed and sha256(raw)==item["sha256"],"source byte/hash mismatch")
                staged_path = Path(item["source"]).name
                path = project/staged_path; path.write_bytes(raw)
                code,names = census(raw,item["namespace"])
                require(names==item["theorems"],"manifest differs from exact theorem census")
                imports = re.findall(r"(?m)^\s*(?:public\s+)?import\s+([^\s]+)",code)
                require(imports and all(n=="Mathlib" or n.startswith("Mathlib.") or n in previous for n in imports),"unexpected/unbuilt import")
                require(len(imports)==len(re.findall(r"\bimport\b",code)),"unsupported import syntax")
                binding.update(source_bytes=len(raw),git_blob=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),imports=imports)
                objects,_ = compile_module(staged_path,item["module"],"module-"+str(number))
                binding.update(objects=objects,compile="passed",kernel_replay="passed")
                passed.append(item); previous.add(item["module"])
            except Exception as error:
                binding.update(state="failed",failure=str(error)); failures.append(item["source"])
                print("MODULE_FAILURE "+item["source"]+": "+str(error),flush=True)
            checkpoint()
        require(passed,"no helper module passed compilation and kernel replay")
        lines = ["import "+item["module"] for item in passed]+["", "/-!", "# Named theorem census for the owned Sun core helper modules", "-/", ""]
        expected = {}
        for item in passed:
            for name in item["theorems"]:
                lines.append("#check @_root_."+name); type_line = len(lines)
                lines.append("#print axioms _root_."+name); expected[len(lines)] = (name,type_line)
        audit = "SunCoreA62eAxiomAudit.lean"; (project/audit).write_text("\n".join(lines)+"\n")
        objects,messages = compile_module(audit,"SunCoreA62eAxiomAudit","named-audit")
        infos = {}
        for m in messages:
            if m.get("severity")=="information" and Path(m.get("fileName","")).name==audit and m.get("pos",{}).get("column")==0:
                infos.setdefault(m["pos"]["line"],[]).append(m["data"])
        for line,(name,type_line) in expected.items():
            reports = infos.get(line,[])
            require(len(reports)==1 and len(infos.get(type_line,[]))==1,"missing/duplicate exact-line audit: "+name)
            report = reports[0].strip()
            if report=="'"+name+"' does not depend on any axioms": axioms=set()
            else:
                match=re.fullmatch(re.escape("'"+name+"'")+r" depends on axioms:\s*\[([^\]]*)\]",report)
                require(match,"unexpected report: "+report)
                axioms={x.strip() for x in match[1].split(",") if x.strip()}
            require(axioms<=ALLOWED_AXIOMS,"forbidden axiom: "+name)
            receipt["named_axioms"][name]={"axioms":sorted(axioms),"report":report,"type":infos[type_line][0]}
        receipt["audit_objects"]=objects
        require(not failures,"helper failures: "+", ".join(failures))
        require(set(receipt["named_axioms"])=={n for item in modules for n in item["theorems"]},"incomplete census")
        receipt["state"]="accepted"
        print("SUN_CORE_HELPERS_ACCEPTED "+json.dumps({"source_commit":commit,"modules":[i["source"] for i in modules],"theorems":len(receipt["named_axioms"]),"registered_root":False}),flush=True)
    except Exception as error:
        receipt["state"]="failed"; receipt["failure"]={"type":type(error).__name__,"message":str(error)}
        (out/"failure.txt").write_text(traceback.format_exc()); raise
    finally:
        receipt["finished_at"]=now(); checkpoint()

if __name__=="__main__": main()
