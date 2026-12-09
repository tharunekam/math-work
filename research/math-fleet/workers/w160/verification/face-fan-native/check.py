"""Verify input identities, regenerate the 41 Lean sources and check the full geometric routing target."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

base = Path.cwd()
params = json.loads(Path(__file__).with_name("bindings.json").read_text())
result = base / "result"
result.mkdir(exist_ok=True)
source_dir = result / "sources"
source_dir.mkdir(exist_ok=True)
generated = result / "generated"
formal = base / "formal"
hash256 = lambda data: hashlib.sha256(data).hexdigest()


def show(*args):
    print(*args, flush=True)


def rev(folder):
    return subprocess.check_output(["git", "-C", str(folder), "rev-parse", "HEAD"], text=True).strip()


def checked_inputs():
    assert rev("control") == os.environ["GITHUB_SHA"]
    assert rev("candidate") == params["candidate"]
    assert rev("evidence") == params["evidence"]
    assert rev("runtime") == params["runtime_action_commit"]
    assert rev("formal") == params["formal_commit"]
    inputs = {}
    for name, item in params["inputs"].items():
        folder = base / item["checkout"]
        data = subprocess.check_output(["git", "-C", str(folder), "cat-file", "blob", "HEAD:" + item["path"]])
        git = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        assert (len(data), hash256(data), git) == (item["bytes"], item["sha256"], item["git"]), name
        dest = source_dir / Path(item["path"]).name
        dest.write_bytes(data)
        inputs[name] = dest
    return inputs


def generate(inputs):
    cmd = ["node", str(inputs["emit-router.mjs"]), str(inputs["poly"]), str(inputs["tri"]),
           str(inputs["certificate.json"]), str(inputs["span-data.json"]), str(generated)]
    subprocess.run(cmd, check=True)
    assert (generated / "modules.json").read_bytes() == inputs["modules.json"].read_bytes()
    manifest = json.loads(inputs["modules.json"].read_bytes())
    assert manifest["moduleCount"] == 41 and manifest["nodes"] == 885 and manifest["archives"] == 1006
    for m in manifest["modules"]:
        path = generated / (m["module"] + ".lean")
        data = path.read_bytes()
        assert (len(data), hash256(data)) == (m["bytes"], m["sha256"]), m["module"]
    return manifest


def repair_exact_sources(inputs, manifest):
    # Original input bytes and all 41 generator outputs have already been authenticated.
    # Preserve the originals; compile only the two explicitly patched sources.
    patched = result / "patched"
    patched.mkdir(exist_ok=True)
    changes = []
    def replace_once(name, src, old, new):
        before = src.read_bytes()
        assert before.count(old) == 1, name
        after = before.replace(old, new, 1)
        dest = patched / src.name
        dest.write_bytes(after)
        changes.append({"module": name, "originalSHA256": hash256(before),
                        "patchedSHA256": hash256(after), "originalBytes": len(before),
                        "patchedBytes": len(after)})
        return dest
    inputs["RouterFinal"] = replace_once(
        "RouterFinal", inputs["RouterFinal"],
        "    exact ⟨j, by simpa only [hj, normalized, point]⟩".encode(),
        "    exact ⟨j, by rw [hj] <;> rfl⟩".encode())
    inputs["ArchivedMesh"] = replace_once(
        "ArchivedMesh", generated / "ArchivedMesh.lean",
        "def chart (i : U) : X → ℝ := point (vertices i)".encode(),
        "noncomputable def chart (i : U) : X → ℝ := point (vertices i)".encode())
    # Recheck the concrete mass and inequality prerequisites over exact integers.
    poly = json.loads(inputs["poly"].read_bytes())
    tri = json.loads(inputs["tri"].read_bytes())
    vs, hs, cells = poly["vertices"], poly["constraints"], tri["simplices"]
    assert (len(vs), len(hs), len(cells)) == (78, 24, 1006)
    assert all(len(v) == 10 and sum(v) == 60 for v in vs)
    assert all(len(h) == 10 for h in hs)
    assert all(sum(a*b for a,b in zip(v,h)) >= 0 for v in vs for h in hs)
    assert all(len(c) == len(set(c)) == 10 and all(0 <= j < len(vs) for j in c) for c in cells)
    audit = {"originalRun": 48108900129, "originalJob": 147628153695,
             "changes": changes, "vertexMassChecks": len(vs),
             "integerInequalities": len(vs)*len(hs),
             "archivedCellMemberships": sum(map(len,cells)),
             "originalGeneratorManifestSHA256": hash256((generated / "modules.json").read_bytes())}
    (result / "source-repair.json").write_text(json.dumps(audit, indent=2) + "\n")
    show("Exact two-source repair", json.dumps(audit, sort_keys=True))


def main():
    inputs = checked_inputs()
    manifest = generate(inputs)
    repair_exact_sources(inputs, manifest)
    show("Bound all", len(inputs), "original files and", manifest["moduleCount"], "emitted modules",
         manifest["leanBytes"], "bytes")
    if "--prepare-only" in sys.argv:
        return
    env = os.environ.copy()
    env.update(json.loads((base / "support/runtime.json").read_bytes())["vars"])
    version = subprocess.check_output(["lean", "--version"], cwd=formal, env=env, text=True).strip()
    assert params["compiler_commit"] in version and "4.33.1" in version, version
    state = {"event": rev("control"), "inputs": params, "compiler": version, "checks": {}}
    record = result / "router-checks.json"

    def write():
        record.write_text(json.dumps(state, indent=2) + "\n")

    def check(name, object_file=True):
        target = formal / (name + ".lean")
        cmd = ["lean", "-j1"]
        obj = formal / (name + ".olean")
        if object_file:
            obj.unlink(missing_ok=True)
            cmd += ["-o", obj.name]
        cmd.append(target.name)
        try:
            proc = subprocess.run(cmd, cwd=formal, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, timeout=1800)
            code, stdout = proc.returncode, proc.stdout
        except subprocess.TimeoutExpired as exc:
            code, stdout = 124, (exc.stdout or b"") + b"\nper-module 1800s timeout\n"
        log = stdout.decode(errors="replace")
        (result / (name + ".log")).write_bytes(stdout)
        passed = code == 0 and all(tok not in log for tok in ("sorryAx", "declaration uses 'sorry'", "error:"))
        if object_file:
            passed = passed and obj.is_file() and obj.stat().st_size > 0
        info = {"passed": passed, "exit": code, "command": cmd, "sourceSHA256": hash256(target.read_bytes()),
                "stdoutSHA256": hash256(stdout)}
        if passed and object_file:
            info["objectSHA256"] = hash256(obj.read_bytes())
            info["objectBytes"] = obj.stat().st_size
        state["checks"][name] = info
        write()
        show(name, "PASS" if passed else "FAIL", log[:12000])
        return passed, log

    ordered = [k for k,n in inputs.items() if n.suffix == ".lean" and k != "ArchivedMesh"] + [m["module"] for m in manifest["modules"]]
    for name in ordered:
        src = inputs.get(name, generated / (name + ".lean"))
        (formal / (name + ".lean")).write_bytes(src.read_bytes())
    pending = set(ordered)
    while pending:
        progress = False
        for name in ordered:
            if name not in pending:
                continue
            src = (formal / (name + ".lean")).read_text()
            deps = [s for line in src.splitlines() if line.startswith("import ")
                    for s in line.split()[1:] if s in ordered]
            if any(dep in pending for dep in deps):
                continue
            blocked = [d for d in deps if not state["checks"][d]["passed"]]
            if blocked:
                state["checks"][name] = {"passed": False, "blocked_by": blocked}
                write()
                show(name, "BLOCKED", blocked)
            else:
                check(name)
            pending.remove(name)
            progress = True
        assert progress, "cyclic or unavailable local dependency"
    if all(state["checks"][m]["passed"] for m in ("HeavyMesh", "OriginalSparseMesh")):
        fresh = "import OriginalSparseMesh\n" + "".join("#check "+t+"\n#print axioms "+t+"\n" for t in params["final"])
        (formal / "FreshRouter.lean").write_text(fresh)
        (source_dir / "FreshRouter.lean").write_text(fresh)
        ok, log = check("FreshRouter", False)
        assert ok
        state["axioms"] = {}
        for target in params["final"]:
            match = re.search("'" + re.escape(target) + r"' depends on axioms:\s*\[([^\]]*)\]", log)
            if match:
                names = [x.strip() for x in match[1].split(",") if x.strip()]
            elif "'" + target + "' does not depend on any axioms" in log:
                names = []
            else:
                raise RuntimeError("missing fresh axiom audit " + target)
            assert set(names) <= {"propext", "Classical.choice", "Quot.sound"}, (target, names)
            state["axioms"][target] = names
    state["passed"] = all(v["passed"] for v in state["checks"].values()) and "axioms" in state
    write()
    if not state["passed"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
