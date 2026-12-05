"""Authenticate the exact 398570-byte W40 candidate and rebuild its balanced seed with Lean."""
from hashlib import sha256
import json
import lzma
import os
from pathlib import Path
import re
import subprocess
import sys
import time


HERE = Path(__file__).resolve().parent
RESEARCH = HERE.parents[1]
PROBLEM = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.lean"
OLD_SHA = "6db3ea72e7c23ba2cc27c8c5fb75df26300a54f15cb49826a419147b9a11f4da"
NEW_SHA = "8219ff1b8cc395a31a0320630d7b86fe27d429e4008fa87e5e0256d0d612e3b1"
COMMON_SOURCE = "19c0ef44009c7bd649714114f7fed5f5827369f0eb31f4f8a45652acc4b786f2"
COMMON_OBJECT = "469d40db1ed31d59649f618d7fe88f20d43f19f80476901027274d9e06cff5df"
VERSION = "Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)"
PINS = {
    "world-board/disjoint-seed/Intervals.lean": "7600358b236ed848a048c0e11f1cfc1b1009fd69",
    "world-board/retimed-global/Union.lean": "3290d86f95b0ad45b43c2fb59966836d6195c7b1",
    "world-board/trie/SeedChunks.lean": "57e43cf86fbe9951765f1efe8bea338735343c10",
    "reflection/rotated-pairs.txt": "4eea07a897c52d0230672ef2e4596b6af626d05d",
    "world-board/disjoint-seed/build.py": "c1b4b4987e7ce1265fe83c3b9fc3f4f8b94381c3",
    "world-board/disjoint-seed/assemble.py": "732ce7c13d1665820f596ca0b8df7685940ff91f"
}


def digest(raw):
    return sha256(raw).hexdigest()


def dump(path, obj):
    path.write_text(json.dumps(obj, indent=2) + "\n")


def run(stage, name, cmd, env):
    start = time.monotonic()
    result = subprocess.run(cmd, cwd=stage, env=env, capture_output=True, text=True)
    row = {"command": cmd, "exit_code": result.returncode, "elapsed_seconds": round(time.monotonic()-start, 3),
           "stdout": result.stdout, "stderr": result.stderr}
    dump(stage / (name + ".json"), row)
    if result.returncode or result.stderr or "warning:" in result.stdout or "sorryAx" in result.stdout:
        raise ValueError(f"{name} failed: {result.stdout[-800:]} {result.stderr[-800:]}")
    return row


def restore_verified_pieces(stage):
    """Reuse exactly the completed 60 leaves and 59 joins from the preceding authenticated run."""
    from zipfile import ZipFile

    artifact_id = 15911057701
    expected_digest = "9af87e6444ed0108d0e449635e1ad00c009eb239d8b97e632aabbafacb42d7cd"
    api = "repos/tharunekam/math-work/actions/artifacts/" + str(artifact_id)
    meta = json.loads(subprocess.check_output(["gh","api",api]))
    if (meta["id"] != artifact_id or meta["digest"] != "sha256:"+expected_digest
            or meta["size_in_bytes"] != 31047523 or meta["workflow_run"]["id"] != 47469743997
            or meta["workflow_run"]["head_sha"] != "038f8b4860366571d0416e49a67cfb2bcf2bc07d"):
        raise ValueError("Unexpected prior seed artifact")
    archive = stage / "previous.zip"
    with archive.open("wb") as output:
        subprocess.run(["gh","api",api+"/zip"],stdout=output,check=True)
    if digest(archive.read_bytes()) != expected_digest:
        raise ValueError("Prior archive bytes do not match the pinned digest")
    with ZipFile(archive) as z:
        files = {Path(n).name:n for n in z.namelist()}
        progress = json.loads(z.read(files["progress.json"]))
        receipts = progress["results"]
        if len(receipts) != 122 or receipts[-1]["module"] != "Joined0x1899":
            raise ValueError("The preserved kernel has a different module inventory")
        for row in receipts:
            module = row["module"]
            if not re.fullmatch(r"(?:Union|SeedChunks|Intervals|Disjoint\d+x\d+|Joined\d+x\d+)",module):
                raise ValueError("Unexpected restored module " + module)
            if row["exit_code"] or row["stderr"] or row["common_sha256"] != COMMON_OBJECT or row["lean_version"] != VERSION:
                raise ValueError("Unverified cached module " + module)
            for suffix, key in [(".lean","source_sha256"),(".olean","olean_sha256")]:
                filename = module + suffix
                raw = z.read(files[filename])
                if digest(raw) != row[key]:
                    raise ValueError("Incorrect restored "+filename)
                (stage / filename).write_bytes(raw)
            dump(stage / (module + ".json"), row)
        old = json.loads(z.read(files["DisjointInitial.json"]))
        dump(stage / "previous-final-diagnostic.json",old)
        print("Original wrapper diagnostic:",old["stdout"],old["stderr"],flush=True)
    archive.unlink()
    dump(stage / "restored-pieces.json",{"artifact":artifact_id,"digest":expected_digest,"modules":len(receipts)})


def main():
    stage = Path(sys.argv[1]).resolve()
    stage.mkdir(parents=True, exist_ok=True)
    lean = str(Path(sys.argv[2]).resolve())
    env = dict(os.environ, LEAN_PATH=str(stage))
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if version != VERSION:
        raise ValueError("Unexpected Lean build")
    for name, pin in PINS.items():
        current = subprocess.check_output(["git", "hash-object", str(RESEARCH / name)], text=True).strip()
        if current != pin:
            raise ValueError("Changed independent reference at " + name)
    original = lzma.decompress((HERE.parent / "retimed-global" / (PROBLEM + ".xz")).read_bytes())
    candidate = lzma.decompress((HERE / (PROBLEM + ".xz")).read_bytes())
    if len(original) != 402827 or digest(original) != OLD_SHA or len(candidate) != 398570 or digest(candidate) != NEW_SHA:
        raise ValueError("Submission source differs from the original verified inputs")
    (stage / "original.lean").write_bytes(original)
    text = original.decode()
    prefix = text[:text.index("namespace W40TrieSeed")]
    common = "import Init\n" + prefix.split("\n", 1)[1] + "\n#print axioms W40Joint.tableModels\n"
    if digest(common.encode()) != COMMON_SOURCE:
        raise ValueError("Extracted geometric source differs from the original kernel input")
    (stage / "Common.lean").write_text(common)
    common_receipt = run(stage, "geometric-common", [lean, "-j1", "-DElab.async=false", "-s", "131072", "-o",
                                                      "Common.olean", "Common.lean"], env)
    if digest((stage / "Common.olean").read_bytes()) != COMMON_OBJECT:
        raise ValueError("Recompiled geometric object differs from the original pinned object")
    if common_receipt["stdout"].strip() != "'W40Joint.tableModels' depends on axioms: [propext, Classical.choice, Quot.sound]":
        raise ValueError("Unexpected geometry axiom audit")
    restore_verified_pieces(stage)
    wrapper = stage / "range-lean"
    wrapper.write_text("#!/bin/sh\nfor arg do\n  if [ \"$arg\" = DisjointInitial.lean ]; then\n    exec \"$W40_REAL_LEAN\" -DmaxRecDepth=100000 -DmaxHeartbeats=80000000 \"$@\"\n  fi\ndone\nexec \"$W40_REAL_LEAN\" \"$@\"\n")
    wrapper.chmod(0o755)
    os.environ["W40_REAL_LEAN"] = lean
    subprocess.run([sys.executable, str(HERE / "build.py"), str(stage), str(RESEARCH / "reflection/rotated-pairs.txt"),
                    "--lean", str(wrapper), "--group", "32", "--jobs", "2"], check=True)
    runs = json.loads((stage / "progress.json").read_text())["results"]
    if len(runs) != 123 or runs[-1]["module"] != "DisjointInitial":
        raise ValueError("Incomplete interval construction")
    leaf = [r for r in runs if re.fullmatch(r"Disjoint\d+x\d+", r["module"])]
    merged = [r for r in runs if re.fullmatch(r"Joined\d+x\d+", r["module"])]
    if len(leaf) != 60 or len(merged) != 59 or merged[-1]["module"] != "Joined0x1899":
        raise ValueError("Incomplete root tree")
    for row in runs:
        n = row["module"]
        if (row["exit_code"] or row["stderr"] or "warning:" in row["stdout"] or "sorryAx" in row["stdout"]
                or row["lean_version"] != VERSION or row["common_sha256"] != COMMON_OBJECT
                or row["source_sha256"] != digest((stage / (n+".lean")).read_bytes())
                or row["olean_sha256"] != digest((stage / (n+".olean")).read_bytes())):
            raise ValueError("Module receipt or content differs: "+n)
    audited = runs[-1]["stdout"].strip()
    if not audited.startswith("'W40DisjointInitial.good' depends on axioms: ["):
        raise ValueError("Missing geometric initial-state theorem")
    axioms = audited.split("[",1)[1].rstrip("]").split(", ")
    if not set(axioms) <= {"propext","Classical.choice","Quot.sound"}:
        raise ValueError("Unapproved geometric root axioms")
    run(stage, "inline", [sys.executable, str(HERE/"assemble.py"), str(stage/"original.lean"),
                           str(stage), str(stage/"regenerated.lean")], env)
    if (stage / "regenerated.lean").read_bytes() != candidate:
        raise ValueError("The rebuilt modules differ from the actual 398570-byte candidate")
    native = """import DisjointInitial
open W40Joint W40PackedBoard W40SharedWorlds
def main : IO Unit := do
  let geom := populate members 0 ⟨17329,.empty⟩
  let cached := W40DisjointInitial.normalized
  unless (List.range 2080).all (fun k => W40MaskTrie.get geom.bits k == W40MaskTrie.get cached.bits k) do
    throw (IO.userError "a signed-literal world mask differs")
  IO.println "All 2080 signed-literal columns equal the original geometric initialization."
"""
    (stage / "CompareOriginal.lean").write_text(native)
    comparison = run(stage, "all-columns", [lean,"--run","CompareOriginal.lean"], env)
    if comparison["stdout"].strip() != "All 2080 signed-literal columns equal the original geometric initialization.":
        raise ValueError("Missing complete original seed comparison")
    info = {"run_id": os.environ.get("GITHUB_RUN_ID"),"revision": os.environ.get("GITHUB_SHA"),"candidate":NEW_SHA,
            "original":OLD_SHA,"common_source":COMMON_SOURCE,"common_object":COMMON_OBJECT,"lean":VERSION,"leaves":len(leaf),
            "binary_joins":len(merged),"regions":1899,"worlds":17329,"columns":2080,"term":runs[-1],"whole_board":merged[-1],
            "total_kernel_seconds":round(sum(r["elapsed_seconds"] for r in runs),3),
            "leaf_seconds":round(sum(r["elapsed_seconds"] for r in leaf),3),
            "join_seconds":round(sum(r["elapsed_seconds"] for r in merged),3),"official_single_file":False}
    dump(stage / "balanced-root.json", info)
    print(json.dumps(info), flush=True)


if __name__ == "__main__":
    main()
