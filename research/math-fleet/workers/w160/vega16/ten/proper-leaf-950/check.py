"""Compile and freshly import the signed-coordinate sparse-half transport and its original donor proofs."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import secrets
import shutil
import subprocess
import sys
import traceback

EVIDENCE = Path(sys.argv[1]).resolve()
FORMAL = Path(sys.argv[2]).resolve()
OUTPUT = Path(sys.argv[3]).resolve()
OUTPUT.mkdir(parents=True, exist_ok=True)
HERE = Path(__file__).resolve().parent
PINS = json.loads((HERE / "request.json").read_bytes())
COMMANDS = []
RESULT = {"ok": False, "verdict": "pending", "errors": [], "pins": PINS}
BASE_ENV = {**os.environ, "LEAN_NUM_THREADS": "1"}

def save_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args], text=True).strip()

def command(label, args, cwd, env=None, timeout=1800, echo=True, required=True):
    record = {"label": label, "argv": [str(arg) for arg in args], "cwd": str(cwd),
              "started_at": datetime.now(timezone.utc).isoformat(timespec="seconds")}
    stdout_path = OUTPUT / (label + ".stdout")
    stderr_path = OUTPUT / (label + ".stderr")
    print("BEGIN COMMAND " + json.dumps(record, sort_keys=True), flush=True)
    with stdout_path.open("wb") as stdout, stderr_path.open("wb") as stderr:
        try:
            process = subprocess.run(args, cwd=cwd, env=env or BASE_ENV,
                                     stdout=stdout, stderr=stderr, timeout=timeout)
            status = process.returncode
        except subprocess.TimeoutExpired:
            status = 124
    record.update(exit_code=status, stdout_sha256=digest(stdout_path.read_bytes()),
                  stderr_sha256=digest(stderr_path.read_bytes()),
                  finished_at=datetime.now(timezone.utc).isoformat(timespec="seconds"))
    COMMANDS.append(record)
    (OUTPUT / (label + ".exit")).write_text(str(status) + "\n")
    save_json(OUTPUT / "commands.json", COMMANDS)
    if echo or status:
        for stream in ("stdout", "stderr"):
            print("BEGIN RAW " + label + " " + stream, flush=True)
            print((OUTPUT / (label + "." + stream)).read_text(errors="replace"), end="", flush=True)
            print("\nEND RAW " + label + " " + stream, flush=True)
    print("END COMMAND " + json.dumps(record, sort_keys=True), flush=True)
    if required and status != 0:
        raise RuntimeError(label + " exited " + str(status))
    return status

def fresh(label, imports, targets, input_dir, lean_options, env):
    marker = "W160_CONE_"+secrets.token_hex(16)
    lines = ["import "+name for name in imports]
    lines += ["", '#print "'+marker+'"']
    marker_line = len(lines)
    positions = []
    for declaration in targets:
        lines.append("#check _root_." + declaration)
        check_line = len(lines)
        lines.append("#print axioms _root_." + declaration)
        positions.append((declaration, check_line, len(lines)))
    audit_source = input_dir / ("Audit"+label+".lean")
    audit_source.write_text("\n".join(lines) + "\n")
    command("fresh-"+label, ["lean", *lean_options, str(audit_source)], FORMAL, env, timeout=600)
    messages = [json.loads(line) for line in (OUTPUT / ("fresh-"+label+".stdout")).read_text().splitlines() if line.strip()]
    assert all(message.get("severity") != "error" for message in messages)
    def at(line):
        return [message for message in messages
                if message.get("fileName") == str(audit_source)
                and message.get("severity") == "information"
                and message.get("pos") == {"line": line, "column": 0}
                and not message.get("caption")]
    markers = at(marker_line)
    assert len(markers) == 1 and markers[0]["data"] == marker
    reports = []
    for declaration, check_line, axiom_line in positions:
        checked = at(check_line)
        assert len(checked) == 1 and checked[0]["data"].startswith(declaration)
        audited = at(axiom_line)
        assert len(audited) == 1
        statement = audited[0]["data"].strip()
        match = re.fullmatch(re.escape("'" + declaration + "'") + r" depends on axioms: \[([^\]]*)\]", statement)
        if match:
            axioms = sorted({item.strip() for item in match[1].replace("\n", " ").split(",") if item.strip()})
        else:
            assert statement == "'" + declaration + "' does not depend on any axioms"
            axioms = []
        assert set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}, declaration
        reports.append({"declaration": declaration, "actual_type": checked[0]["data"],
                        "axioms": axioms, "raw_axiom_report": statement})

    return reports

def perform():
    assert git(EVIDENCE, "rev-parse", "HEAD") == os.environ["GITHUB_SHA"]
    assert git(FORMAL, "rev-parse", "HEAD") == PINS["formal"]
    assert (FORMAL / "lean-toolchain").read_text().strip() == PINS["toolchain"]
    package_manifest = json.loads((FORMAL / "lake-manifest.json").read_bytes())
    packages = {entry["name"]: entry["rev"] for entry in package_manifest["packages"]}
    assert packages["mathlib"] == PINS["mathlib"]
    input_dir = OUTPUT / "sources"
    input_dir.mkdir()
    source_rows = {}
    for name,row in PINS["sources"].items():
        raw = (EVIDENCE / row["path"]).read_bytes()
        assert digest(raw) == row["sha256"] and git_blob(raw) == row["git_blob"] and len(raw) == row["bytes"], name
        (input_dir / (name+".lean")).write_bytes(raw)
        source_rows[name] = {"git_blob":git_blob(raw),"sha256":digest(raw),"source":row["path"]}
    group = os.environ["W160_GROUP"]
    targets = PINS["groups"][group]
    all_sources = (HERE/"native-inputs.json").read_bytes()
    assert git_blob(all_sources) == PINS["native_inputs_blob"]
    generated = json.loads(all_sources)
    for row in PINS["all_compiler_source_bindings"]:
        assert git_blob((EVIDENCE/row["path"]).read_bytes()) == row["git_blob"]
    original = json.loads((OUTPUT/"original-donor-bindings.json").read_bytes())
    donor_ids = sorted(set(d for n in targets for d in generated[str(n)]["donors"]))
    for d in donor_ids:
        name = "Root"+str(d)
        raw = (OUTPUT/"original-donors"/str(d)/(name+".lean")).read_bytes()
        assert digest(raw) == original[name]["source_sha256"]
        (input_dir/(name+".lean")).write_bytes(raw)
        source_rows[name] = {"git_blob":git_blob(raw),"sha256":digest(raw),"original_job":original[name]["original_job"]}
    for n in targets:
        info = generated[str(n)]
        packet = HERE/("root-"+str(n)+".json")
        assert git_blob(packet.read_bytes()) == PINS["certificate_blobs"][str(n)]
        temp = OUTPUT/("generated-"+str(n))
        command("emit-"+str(n), ["node",str(HERE/"emit.mjs"),str(n),str(EVIDENCE/PINS["geometry"]),str(temp)], EVIDENCE, timeout=180)
        emitted = json.loads((OUTPUT/("emit-"+str(n)+".stdout")).read_bytes())
        assert emitted["modules"] == info["order"] and emitted["independent"]["root"] == n
        for name in info["order"]:
            fn = name+".lean"
            raw = (temp/fn).read_bytes()
            pin = info["sources"][fn]
            assert pin["bytes"]==len(raw) and pin["git_blob"]==git_blob(raw) and pin["sha256"]==digest(raw)
            if name in source_rows:
                assert (input_dir/fn).read_bytes() == raw and source_rows[name]["git_blob"] == pin["git_blob"], name
                continue
            (input_dir/fn).write_bytes(raw)
            source_rows[name] = pin
        shutil.rmtree(temp)
    shutil.copyfile(FORMAL/"lean-toolchain", OUTPUT/"lean-toolchain")
    shutil.copyfile(FORMAL/"lake-manifest.json", OUTPUT/"lake-manifest.json")
    save_json(OUTPUT/"source-binding.json",source_rows)
    command("install-toolchain", ["elan", "toolchain", "install", PINS["toolchain"]], FORMAL, timeout=900)
    command("compiler-version", ["lean", "--version"], FORMAL, timeout=60)
    version = (OUTPUT / "compiler-version.stdout").read_text().strip()
    assert "version 4.33.1" in version and PINS["lean_commit"] in version
    status = command("mathlib-cache-1", ["lake", "exe", "cache", "get"], FORMAL,
                     timeout=1800, echo=False, required=False)
    if status != 0:
        command("mathlib-cache-2", ["lake", "exe", "cache", "get"], FORMAL, timeout=1800, echo=False)
    actual_packages = {}
    for name, expected in packages.items():
        actual = git(FORMAL / ".lake/packages" / name, "rev-parse", "HEAD")
        assert actual == expected, name
        actual_packages[name] = actual
    save_json(OUTPUT / "actual-package-revisions.json", actual_packages)

    command("lean-path", ["lake", "env", "printenv", "LEAN_PATH"], FORMAL, timeout=120)
    paths = (OUTPUT / "lean-path.stdout").read_text().strip().split(os.pathsep)
    objects = OUTPUT / "objects"
    objects.mkdir()
    env = {**BASE_ENV, "LEAN_PATH": os.pathsep.join([str(objects), *[str((FORMAL / p).resolve()) for p in paths if p]])}
    save_json(OUTPUT / "lean-import-paths.json", env["LEAN_PATH"].split(os.pathsep))
    lean_options = ["-j1","--root="+str(input_dir),"--json"]
    modules = {}
    def build(name):
        source = input_dir/(name+".lean")
        original_hash = digest(source.read_bytes())
        status = command("module-"+name,["lean",*lean_options,"-o",str(objects/(name+".olean")),str(source)], FORMAL, env, timeout=1800,required=False)
        raw_stdout = OUTPUT/("module-"+name+".stdout")
        messages = [] if status else [json.loads(line) for line in raw_stdout.read_text().splitlines() if line]
        ok = (status == 0 and digest(source.read_bytes()) == original_hash and (objects/(name+".olean")).is_file()
              and all(m.get("severity")!="error" and "declaration uses 'sorry'" not in m.get("data","") for m in messages))
        modules[name] = {"ok":ok,"exit":status,"source_sha256":original_hash,"stdout_sha256":digest(raw_stdout.read_bytes())}
        if ok:
            modules[name]["object_sha256"] = digest((objects/(name+".olean")).read_bytes())
        save_json(OUTPUT/"module-statuses.json",modules)
        return ok
    for name in PINS["core_order"]:
        if not build(name): raise RuntimeError("Common module rejected: "+name)
    common_reports = fresh("Common",["TenCones"],["W160TenSigned.signed_cover","W160TenCones.dual_nonnegative","W160TenCones.transport"],input_dir,lean_options,env)
    save_json(OUTPUT/"common-fresh.json",common_reports)
    for d in donor_ids:
        build("Root"+str(d))
    reports = {}
    for n in targets:
        info = generated[str(n)]
        try:
            failed = [d for d in info["donors"] if not modules["Root"+str(d)]["ok"]]
            if failed: raise ValueError("Required donor modules rejected: "+str(failed))
            for name in info["order"]:
                if name in modules and modules[name]["ok"]:
                    continue
                if not build(name): raise ValueError("Root module rejected: "+name)
            target = "W160TenRoot"+str(n)+".sparse_root"
            report = fresh("Root"+str(n),["Root"+str(n)],[target],input_dir,lean_options,env)
            reports[str(n)] = {"ok":True,"declarations":report,"donors":info["donors"],"modules":info["order"]}
        except Exception:
            reports[str(n)] = {"ok":False,"diagnostic":traceback.format_exc()}
        save_json(OUTPUT/"per-root-results.json",reports)
        print("ROOT RESULT "+str(n)+" "+json.dumps(reports[str(n)],sort_keys=True),flush=True)
    good = all(v["ok"] for v in reports.values()) and len(reports)==len(targets)
    RESULT.update(ok=good, verdict="accepted" if good else "failed",group=group,compiler=version,
                  per_root=reports, common=common_reports,run_commit=os.environ["GITHUB_SHA"])

try:
    perform()
except Exception:
    details = traceback.format_exc()
    RESULT.update(ok=False, verdict="failed")
    RESULT["errors"].append(details)
    (OUTPUT / "failure.txt").write_text(details)
    print(details, flush=True)
finally:
    save_json(OUTPUT / "verdict.json", RESULT)
    save_json(OUTPUT / "commands.json", COMMANDS)
    print("NATIVE W160 DIRECT CONE GROUP VERDICT " + json.dumps(RESULT, sort_keys=True), flush=True)
raise SystemExit(0 if RESULT["ok"] else 1)
