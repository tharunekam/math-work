"""Run an unchanged pinned checker on one immutable candidate, or rehearse its lint only."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time


HERE = Path(__file__).resolve().parent
WORKSPACE = HERE.parents[4]


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def expect(condition, message):
    if not condition:
        raise SystemExit(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proof", required=True, type=Path)
    parser.add_argument("--sha256", required=True)
    parser.add_argument("--head", help="Unreferenced or existing candidate Git commit, read back separately")
    parser.add_argument("--head-blob", help="Git blob at proofs/<id>.lean in that exact commit")
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--pins", type=Path, default=HERE/"PINS.json")
    parser.add_argument("--stage", type=Path, default=HERE.parents[2]/"erdos-charge-stage")
    parser.add_argument("--lint-only", action="store_true")
    args = parser.parse_args()
    pins = json.loads(args.pins.read_text())
    expect(pins.get("repository") == "tharunekam/open-math-agents"
           and pins.get("publication_repository") == pins["repository"], "Expected the authorized project repository")
    candidate = args.proof.read_bytes()
    sha = hashlib.sha256(candidate).hexdigest()
    blob = git_blob(candidate)
    expect(sha == args.sha256, "Selected candidate differs from the reviewed SHA256")
    if args.head is not None or args.head_blob is not None:
        expect(bool(re.fullmatch(r"[0-9a-f]{40}", args.head or "")), "A complete candidate head and blob pair is required")
        expect(blob == args.head_blob, "Selected proof differs from its candidate-head Git blob")
    stage = args.stage.resolve()
    for group in ("checker_git_blobs", "data_git_blobs", "merged_import_blobs"):
        for relative, expected in pins[group].items():
            expect(git_blob((stage/relative).read_bytes()) == expected, "Stage pin mismatch: " + relative)
    runtime = WORKSPACE/"lean-runtime"
    fc = runtime/"formal-conjectures"
    for repo, field in ((fc,"formal_conjectures"),(fc/".lake/packages/mathlib","mathlib")):
        head = subprocess.check_output(["git","-C",str(repo),"rev-parse","HEAD"],text=True).strip()
        expect(head == pins[field], "Runtime pin mismatch: " + field)
    expect((fc/"lean-toolchain").read_text().strip()==pins["lean_toolchain"], "Lean toolchain pin mismatch")
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    isolated = out/"stage"
    (isolated/"proofs").mkdir(parents=True)
    shutil.copytree(stage/"tools", isolated/"tools")
    for name in ("data","reductions","statements"):
        if (stage/name).exists():
            (isolated/name).symlink_to(stage/name, target_is_directory=True)
    relative = "proofs/"+pins["target"]+".lean"
    (isolated/relative).write_bytes(candidate)
    report = {"mode":"lint_only" if args.lint_only else "official","target":pins["target"],
              "path":relative,"proof_sha256":sha,"git_blob":blob,"bytes":len(candidate),
              "candidate_head":args.head,"repository":pins["repository"],
              "dependency_reference_commit":pins["dependency_reference_commit"],"checker_revision":pins["checker_revision"],
              "checker_blobs":pins["checker_git_blobs"],"official_attempted":False}
    lint = subprocess.run([sys.executable,"-I","tools/lint.py",relative,"data/catalog.json"],cwd=isolated,
                          stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (out/"lint.json").write_bytes(lint.stdout)
    report["lint_exit_code"] = lint.returncode
    def save():
        (out/"EVIDENCE.json").write_text(json.dumps(report, indent=2)+"\n")
    save()
    expect(lint.returncode==0, "Lint failed; see lint.json")
    parsed = json.loads(lint.stdout)
    expected = {"type":"step","problem":pins["target"],"target":pins["statement"],
                "imports":pins["module"],"theorem":"OMA.solution","ok":True}
    expect(all(parsed.get(k)==v for k,v in expected.items()), "Unexpected exact lint target")
    if args.lint_only:
        print("Lint passed. Whole-root proof and official verdict are outside this lint-only run.")
        return
    command = ["bash","-c",
        'source "$1" && export LEAN_NUM_THREADS=1 && exec bash "$2" exclusive "$3" -- bash tools/check.sh "$4" "$5"',
        "official-h2",str(runtime/"env.sh"),str(WORKSPACE/"parallel-system/tools/runtime_lock.sh"),
        str(runtime),relative,str(out/"verdict.json")]
    report.update(official_attempted=True,command=command)
    save()
    start = time.monotonic()
    with (out/"process.log").open("wb") as log:
        completed = subprocess.run(command,cwd=isolated,stdout=log,stderr=subprocess.STDOUT)
    report.update(exit_code=completed.returncode, elapsed_seconds=round(time.monotonic()-start,3))
    verdict_file=out/"verdict.json"
    if verdict_file.is_file():
        verdict=json.loads(verdict_file.read_text())
        report.update(verdict=verdict.get("verdict"),reason=verdict.get("reason"),
                      verdict_sha256=hashlib.sha256(verdict_file.read_bytes()).hexdigest())
    report["staged_after_sha256"]=hashlib.sha256((isolated/relative).read_bytes()).hexdigest()
    save()
    expect(report["staged_after_sha256"]==sha,"Staged proof changed during the check")
    expect(completed.returncode==0 and report.get("verdict")=="accepted",
           "Official checker did not accept; inspect EVIDENCE.json and verdict.json")
    expect(all(verdict.get(k)==v for k,v in expected.items()),"Official verdict names a different target")
    label = " at candidate head " + args.head if args.head else " in the local reference-input stage"
    print("Official checker accepted " + sha + label)


if __name__=="__main__":
    main()
