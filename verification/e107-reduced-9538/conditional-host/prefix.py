"""Verify the exact V6 prefix as an implication, using its registered parent."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
import traceback


AUTHOR = "4bad743801321f5359f9486352567862126fe4e4"
HARNESS = "9d31c5b4339fed9eb089c11b16d6ecb4845d913d"
CANONICAL = "610e22c7334495b24a8b82ede49a98303c595010"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
SOURCE = "aa31b6ff6c9c504b39757ba267abad09db128101d98ee9335c8dc39e52215222"
RAW_PREFIX = "7989b70c5692300f45a4e496b5671381596f071077d3bac580127aed5ef375a2"
DIAGNOSTIC = "ca1b10bd76db6053082cb17818991b3b96f7b1cb4e9aa533a8f01dcc7c6c9fda"
PARENT = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1"
PARENT_SHA = "b2ffad0e13cbdfc0b702642ce567ec787e6d714599d1b3fcb9b9a642f313adb1"
MODULE = "OMAReductions.R_" + PARENT.replace(".", "_")
PROOF = f"proofs/{PARENT}.H2.lean"
NAME = "E107ConditionalPrefix"
THEOREM = "OMA.E107CompactProof.target_from_checks"
TAIL = b"\n#print axioms target_from_checks\nend OMA.E107CompactProof\n"
BOUNDARY = b"set_option maxHeartbeats 0 in\nset_option maxRecDepth 131072 in\nprivate theorem every_case"


def check(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def write_json(path, obj):
    path.write_text(json.dumps(obj, indent=2) + "\n", encoding="utf-8")


def project(data):
    check(sha(data) == SOURCE and data.count(BOUNDARY) == 1, "unexpected full source or boundary")
    raw = data[:data.index(BOUNDARY)]
    check(len(raw.splitlines()) == 3404 and sha(raw) == RAW_PREFIX, "wrong original prefix")
    out = raw + TAIL
    check(sha(out) == DIAGNOSTIC and raw.splitlines()[0] == ("import " + MODULE).encode(),
          "wrong diagnostic or import")
    return out


def head(repo):
    return subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()


def run():
    root = Path(os.environ["GITHUB_WORKSPACE"])
    if os.name == "nt":
        command = ('export PATH="/usr/bin:$(cygpath -u "$E107_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8; '
                   'export GITHUB_WORKSPACE="$(cygpath -u "$GITHUB_WORKSPACE")"; cd "$GITHUB_WORKSPACE"; '
                   'exec /usr/bin/python3 -I diagnostic/verification/e107-reduced-9538/conditional-host/prefix.py run')
        subprocess.run([r"C:\msys64\usr\bin\bash.exe", "--noprofile", "--norc", "-c", command],
                       env=dict(os.environ, MSYSTEM="MSYS", CHERE_INVOKING="1"), check=True)
        return
    root = root.resolve()
    canonical, formal, results = root/"canonical", root/"formal", root/"results"
    binding = json.loads((results/"binding.json").read_bytes())
    check(binding["author_commit"] == AUTHOR and binding["driver"] == HARNESS and
          binding["sha256"] == SOURCE and binding["canonical"] == CANONICAL, "unexpected source binding")
    check(head(canonical) == CANONICAL and head(formal) == FORMAL and head(root/"harness") == HARNESS
          and head(root/"diagnostic") == os.environ["GITHUB_SHA"], "checkout changed")
    check(json.loads((results/"dependency-pins.json").read_bytes())["mathlib"] == MATHLIB, "wrong Mathlib")
    check(LEAN in subprocess.check_output(["lean", "--version"], text=True), "wrong Lean")
    for name, item in binding["inputs"].items():
        check(sha((canonical/name).read_bytes()) == item["sha256"], "changed trusted input: " + name)
    parent_path = "reductions/" + PARENT + ".lean"
    check(binding["inputs"][parent_path]["sha256"] == PARENT_SHA and
          binding["inputs"][parent_path]["blob"] == "d059dd3b395b1106ce8620566f0614a5247c4f27",
          "wrong registered parent")
    source = project((canonical/PROOF).read_bytes())
    (formal/(NAME+".lean")).write_bytes(source)
    (results/(NAME+".lean")).write_bytes(source)
    script = (canonical/"tools/check.sh").read_bytes()
    cut = b"lap lean\nSUB="
    check(script.count(cut) == 1, "unrecognized checker stage boundary")
    stage = script.split(cut, 1)[0]
    check(b'LOG="$(timeout 1200 lake build "$MODULE"' in stage, "upstream parent build missing")
    stage_file = results/"registered-parent-stage.sh"
    stage_file.write_bytes(stage)
    # Keep $0=tools/check.sh exactly as the original's ROOT calculation expects.
    receipt = {"status":"incomplete", "scope":"conditional prefix through target_from_checks",
               "official_submission_verdict":False, "proves_all_990_numerical_checks":False,
               "author":AUTHOR, "source_sha256":SOURCE, "raw_prefix_sha256":RAW_PREFIX,
               "diagnostic_sha256":DIAGNOSTIC, "diagnostic_commit":head(root/"diagnostic"),
               "canonical":CANONICAL, "formal":FORMAL, "mathlib":MATHLIB, "lean":LEAN,
               "checker_sha256":sha(script), "checker_initial_segment_sha256":sha(stage),
               "registered_parent":MODULE, "parent_sha256":PARENT_SHA, "commands":[]}
    saved = results/"conditional-receipt.json"
    try:
        def timed(label, cmd, cwd, secs):
            tick = time.monotonic()
            path = results/(label+".log")
            record = {"phase":label, "argv":cmd, "cwd":str(cwd), "timeout":secs,
                      "start":datetime.datetime.now(datetime.timezone.utc).isoformat()}
            receipt["commands"].append(record)
            write_json(saved, receipt)
            with path.open("wb") as f:
                try:
                    p = subprocess.run(cmd, cwd=cwd, env=dict(os.environ, OMA_FC=str(formal)),
                                       stdout=f, stderr=subprocess.STDOUT, timeout=secs)
                    rc = p.returncode
                except subprocess.TimeoutExpired:
                    rc = 124
            record.update(exit_code=rc, duration=round(time.monotonic()-tick, 2), log_sha256=sha(path.read_bytes()))
            write_json(saved, receipt)
            check(rc == 0, f"{label} returned {rc}; see {path.name}")
            return path
        timed("parent-stage", ["bash", "-c", 'source "$3"', "tools/check.sh", PROOF,
                              str(results/"parent-stage-failure.json"), str(stage_file)], canonical, 1800)
        staged = formal/(MODULE.replace(".", "/")+".lean")
        lib = formal/".lake/build/lib/lean"
        parent_obj = lib/(MODULE.replace(".", "/")+".olean")
        check(staged.is_file() and sha(staged.read_bytes()) == PARENT_SHA, "wrong staged parent")
        receipt["parent_object_sha256"] = sha(parent_obj.read_bytes())
        out = lib/(NAME+".olean")
        log = timed("prefix-elaboration", ["lake", "env", "lean", "-j1", "-DElab.async=false",
                    "--json", "-o", str(out.relative_to(formal)), NAME+".lean"], formal, 3600)
        infos = []
        for line in log.read_text(encoding="utf-8", errors="replace").splitlines():
            try:
                message = json.loads(line)
            except ValueError:
                continue
            if isinstance(message,dict) and message.get("severity") == "information":
                infos.append(message)
        position = len(source[:-len(TAIL)].splitlines()) + 2
        records = [m for m in infos if m.get("pos",{}).get("line") == position
                   and Path(m.get("fileName","")).name == NAME+".lean"]
        pattern = "'" + re.escape(THEOREM) + r"' depends on axioms:\s*\[([^\]]*)\]"
        exact = [re.fullmatch(pattern, m.get("data","").strip()) for m in records]
        matches = [m for m in exact if m]
        check(len(matches) == 1, "expected the exact theorem's axiom report at its final audit line")
        axioms = [s.strip() for s in matches[0][1].split(",")]
        check(sorted(axioms) == ["Classical.choice","Quot.sound","propext"], "unexpected axioms")
        receipt.update(axioms=axioms, axiom_line=position, object_sha256=sha(out.read_bytes()))
        timed("prefix-kernel", ["lake", "env", "leanchecker", NAME], formal, 2400)
        receipt["status"] = "verified conditional implication"
    finally:
        write_json(saved, receipt)


if __name__ == "__main__":
    try:
        if sys.argv[1] == "emit":
            Path(sys.argv[3]).write_bytes(project(Path(sys.argv[2]).read_bytes()))
        elif sys.argv[1] == "run":
            run()
        else:
            raise ValueError("usage: prefix.py emit SOURCE OUTPUT | run")
    except Exception:
        traceback.print_exc()
        sys.exit(1)
