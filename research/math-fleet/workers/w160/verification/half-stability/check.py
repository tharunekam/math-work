"""Rebuild both dependencies and the real sparse-half transport on the pinned runtime."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path.cwd()
FORMAL = ROOT / "formal"
RESULT = ROOT / "result"
PINS = json.loads(Path(__file__).with_name("bindings.json").read_text())
TARGETS = PINS["targets"]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def checkout(directory):
    return subprocess.check_output(["git", "-C", directory, "rev-parse", "HEAD"], text=True).strip()


def main():
    RESULT.mkdir(exist_ok=True)
    (RESULT / "sources").mkdir(exist_ok=True)
    state = {"event": checkout("control"), "evidence": checkout("evidence"),
             "action": checkout("runtime"), "sources": {}, "checks": {}}
    assert state["event"] == os.environ["GITHUB_SHA"]
    assert state["evidence"] == PINS["source_base"]
    assert state["action"] == PINS["runtime_action_commit"]
    runtime = json.loads((ROOT / "support/runtime.json").read_text())["vars"]
    env = os.environ.copy()
    for key, value in runtime.items():
        env[key] = value.replace("@WORK@", str(ROOT)).replace("@TEMP@", os.environ["RUNNER_TEMP"])
    version = subprocess.check_output(["lean", "--version"], env=env, text=True).strip()
    state["lean"] = version
    assert "4.33.1" in version and PINS["compiler_commit"][:7] in version, version

    def save():
        (RESULT / "check.json").write_text(json.dumps(state, indent=2) + "\n")

    def check(module, emit_object):
        command = ["lean", "-j1"]
        obj = FORMAL / (module + ".olean")
        if emit_object:
            obj.unlink(missing_ok=True)
            command += ["-o", obj.name]
        command.append(module + ".lean")
        child = subprocess.run(command, cwd=FORMAL, env=env, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT)
        (RESULT / (module + ".log")).write_bytes(child.stdout)
        detail = {"command": command, "exit": child.returncode, "stdout_sha256": sha(child.stdout)}
        state["checks"][module] = detail
        save()
        log = child.stdout.decode("utf-8")
        print(module, child.returncode, log, flush=True)
        if child.returncode != 0 or any(token in log for token in ("sorryAx", "declaration uses 'sorry'", "error:")):
            raise RuntimeError("Lean failed for " + module)
        if emit_object:
            detail["object_sha256"] = sha(obj.read_bytes())
            detail["object_bytes"] = obj.stat().st_size
            assert detail["object_bytes"] > 0
            save()
        return log

    for module in ("RobustHalf", "Interpolation", "HalfStability"):
        pin = PINS["sources"][module]
        tree = "control" if module == "HalfStability" else "evidence"
        data = (ROOT / tree / pin["path"]).read_bytes()
        assert (len(data), sha(data), git_blob(data)) == (pin["bytes"], pin["sha256"], pin["git_blob"])
        state["sources"][module] = pin
        (FORMAL / (module + ".lean")).write_bytes(data)
        (RESULT / "sources" / (module + ".lean")).write_bytes(data)
        save()
        check(module, True)

    fresh = "import HalfStability\n" + "".join("#check " + t + "\n#print axioms " + t + "\n" for t in TARGETS)
    (FORMAL / "FreshHalfStability.lean").write_text(fresh)
    (RESULT / "sources/FreshHalfStability.lean").write_text(fresh)
    log = check("FreshHalfStability", False)
    state["axioms"] = {}
    for target in TARGETS:
        match = re.search("'" + re.escape(target) + r"' depends on axioms:\s*\[([^\]]*)\]", log)
        if match:
            deps = [word.strip() for word in match[1].split(",") if word.strip()]
        elif "'" + target + "' does not depend on any axioms" in log:
            deps = []
        else:
            raise ValueError("missing fresh axiom report for " + target)
        assert not set(deps) - {"propext", "Classical.choice", "Quot.sound"}, (target, deps)
        state["axioms"][target] = deps
    state["passed"] = True
    save()


if __name__ == "__main__":
    main()
