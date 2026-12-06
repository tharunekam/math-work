"""Read the original checked object, build the actual registered H1 module and compare Lean expressions."""
import hashlib
import json
from pathlib import Path
import subprocess
import zipfile

from archive_complete_proofs import download, original_final

ROOT = Path.cwd()
WORKER = ROOT / "evidence" / "research/math-fleet/workers/w402"
CANONICAL = ROOT / "canonical"
FORMAL = ROOT / "formal"
OUT = ROOT / "canonical-expression"
MODULE = "OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1"
TARGET = "OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1.H1"
CANONICAL_HEAD = "0281fef4f7e05d7174d6a5e12872b1117cc1d402"


def git(repo, rev):
    return subprocess.check_output(["git", "rev-parse", rev], cwd=repo, text=True).strip()


def recorded(label, args, cwd, timeout):
    with (OUT / (label + ".log")).open("wb") as log:
        result = subprocess.run([str(arg) for arg in args], cwd=cwd, stdout=log, stderr=subprocess.STDOUT, timeout=timeout)
    log = (OUT / (label + ".log")).read_bytes()
    receipt = {"command": list(map(str, args)), "cwd": str(cwd), "exit": result.returncode,
               "output_sha256": hashlib.sha256(log).hexdigest()}
    (OUT / (label + ".json")).write_text(json.dumps(receipt, indent=2) + "\n")
    print(label, result.returncode, log[-4500:].decode("utf-8", errors="replace"), flush=True)
    result.check_returncode()
    return log


def main():
    OUT.mkdir()
    plan = json.loads((WORKER / "publication/two-complete-proofs.json").read_bytes())
    proof, = (row for row in plan["proofs"] if row["name"] == "eight-distances")
    archive, = (row for row in plan["archives"] if row["id"] == proof["final_artifact"])
    if (git(CANONICAL, "HEAD") != CANONICAL_HEAD or git(FORMAL, "HEAD") != plan["formal"]
            or git(CANONICAL, "HEAD:" + plan["canonical"]["parent"]["path"]) != plan["canonical"]["parent"]["blob"]):
        raise ValueError("upstream statement or original formal-conjectures project differs")
    download(archive, OUT)
    zipped = OUT / (str(archive["id"]) + ".zip")
    original = original_final(zipped, proof)
    with zipfile.ZipFile(zipped) as files:
        names = files.namelist()
        original_objects = [s for s in names if Path(s).name == "W402Final.olean"]
        final_sources = [s for s in names if Path(s).name == "W402Final.lean"]
        if len(original_objects) != 1 or len(final_sources) != 1:
            raise ValueError("ambiguous original theorem archive")
        obj = files.read(original_objects[0])
        lean = files.read(final_sources[0])
    if hashlib.sha256(obj).hexdigest() != proof["olean"] or hashlib.sha256(lean).hexdigest() != proof["source_sha256"]:
        raise ValueError("original theorem source or object differs")
    (OUT / "W402Final.olean").write_bytes(obj)
    version = subprocess.check_output(["lean", "--version"], cwd=FORMAL, text=True).strip()
    if plan["compiler"] not in version:
        raise ValueError("Lean build differs")
    recorded("formal-cache", ["lake", "exe", "cache", "get"], FORMAL, 2100)
    if git(FORMAL / ".lake/packages/mathlib", "HEAD") != plan["mathlib"]:
        raise ValueError("formal-conjectures resolved a different Mathlib")
    with (FORMAL / "lakefile.toml").open("a", encoding="utf-8") as config:
        for library in ["OMAStatements", "OMAReductions"]:
            (FORMAL / library).mkdir(exist_ok=True)
            config.write(f'\n[[lean_lib]]\nname = "{library}"\nglobs = ["{library}.+"]\n'
                         'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
    recorded("stage-canonical", ["lean", "--run", CANONICAL / "tools/oma_stage.lean", CANONICAL, MODULE, "--git"],
             FORMAL, 180)
    recorded("build-canonical", ["lake", "build", MODULE], FORMAL, 1800)
    canonical_object = FORMAL / ".lake/build/lib/lean" / (MODULE.replace(".", "/") + ".olean")
    canonical_source = FORMAL / (MODULE.replace(".", "/") + ".lean")
    source = (CANONICAL / plan["canonical"]["parent"]["path"]).read_bytes()
    if source != canonical_source.read_bytes():
        raise ValueError("built canonical module does not contain exactly the registered source")
    read_lean = WORKER / "publication/CompareRegistered.lean"
    result = recorded("compare-elaborated-propositions",
                      ["lean", "-DwarningAsError=true", "--run", read_lean, OUT / "W402Final.olean", canonical_object],
                      FORMAL, 120)
    result_str = result.decode("utf-8").strip()
    prefix = "W402_REGISTERED_EXPRESSION alpha_equivalent=true "
    if not result_str.startswith(prefix) or len(result_str.splitlines()) != 1:
        raise ValueError("missing unique comparison of both original compiled expressions")
    final = {"canonical": CANONICAL_HEAD, "canonical_parent": plan["canonical"]["parent"],
             "registered_declaration": TARGET, "compiled_olean_sha256": hashlib.sha256(canonical_object.read_bytes()).hexdigest(),
             "original_source_sha256": proof["source_sha256"], "original_olean_sha256": proof["olean"],
             "worker_run": proof["run"], "worker_job": proof["job"], "original_receipt": original,
             "formal": plan["formal"], "mathlib": plan["mathlib"], "version": version,
             "stage_blob": git(CANONICAL, "HEAD:tools/oma_stage.lean"), "result": result_str}
    (OUT / "exact-type.json").write_text(json.dumps(final, indent=2) + "\n")
    print("W402_REGISTERED_TYPE_RECEIPT " + json.dumps(final), flush=True)


if __name__ == "__main__":
    main()
