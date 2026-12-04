"""Run the unmodified upstream proposal CLI against its exact catalogue snapshot."""

import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys


CANONICAL = "bfea716eb2a6808ab6c3382a016dde96352682da"
VALIDATOR = "tools/proposal_check.py"
VALIDATOR_SHA = "204458f61c5514d4e192661aa80bc0aa479a51cf46ffdf3cf29f43a6f366789f"
CANDIDATE = "content/proposals/oeis-a382837-positive-density.json"
CANDIDATE_SHA = "fe7bbace5be592f08b6bd5a6f3a22b14202f0fe5e606be785890d472789a9cc8"
DATA = ("data/catalog.json", "data/extra.json", "data/extra2.json", "data/extra3.json.gz")


def sha256(contents):
    return hashlib.sha256(contents).hexdigest()


def write_json(path, document):
    path.write_text(json.dumps(document, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def read_git(root, *arguments):
    return subprocess.check_output(["git", "-C", str(root), *arguments])


def catalogue_inventory(canonical):
    tree = read_git(canonical, "ls-tree", "-rz", "--full-tree", "HEAD", "--",
                    VALIDATOR, *DATA, "content/proposals")
    entries = {}
    for entry in tree.split(b"\0"):
        if not entry:
            continue
        metadata, encoded_path = entry.split(b"\t", 1)
        path = encoded_path.decode("utf-8")
        name = Path(path)
        if path not in (VALIDATOR, *DATA) and not (
            name.parent == Path("content/proposals") and name.name.endswith(".json")
        ):
            continue
        mode, kind, git_blob = metadata.decode("ascii").split()
        if kind != "blob" or mode not in {"100644", "100755"}:
            raise ValueError(f"Expected regular tracked file at {path}")
        data = (canonical / path).read_bytes()
        blob_header = f"blob {len(data)}\0".encode("ascii")
        if hashlib.sha1(blob_header + data).hexdigest() != git_blob:
            raise ValueError(f"Checkout differs from the pinned Git object at {path}")
        entries[path] = {"git_blob": git_blob, "sha256": sha256(data), "bytes": len(data)}
    for path in (VALIDATOR, *DATA):
        if path not in entries:
            raise ValueError(f"Required catalogue input missing at {path}")
    return entries


def run(canonical, output, research_commit):
    output.mkdir(parents=True, exist_ok=True)
    commit = read_git(canonical, "rev-parse", "HEAD").decode("ascii").strip()
    if commit != CANONICAL:
        raise ValueError(f"Unexpected canonical commit {commit}")
    inventory = catalogue_inventory(canonical)
    inventory_path = output / "input-inventory.json"
    write_json(inventory_path, inventory)
    if inventory[VALIDATOR]["sha256"] != VALIDATOR_SHA:
        raise ValueError("Unexpected official validator SHA-256")
    candidate = Path(__file__).with_name(Path(CANDIDATE).name).read_bytes()
    if sha256(candidate) != CANDIDATE_SHA:
        raise ValueError("Unexpected proposal SHA-256")
    shutil.copyfile(canonical / VALIDATOR, output / "proposal_check.py")
    (output / Path(CANDIDATE).name).write_bytes(candidate)
    target = canonical / CANDIDATE
    occupied = CANDIDATE in inventory or target.exists() or target.is_symlink()
    receipt = {
        "kind": "official_proposal_format_and_catalogue_check_at_snapshot",
        "research_commit": research_commit,
        "canonical_repository": "lefttosolve2/open-math-agents",
        "canonical_commit": commit,
        "official_validator": inventory[VALIDATOR],
        "candidate_path": CANDIDATE,
        "candidate_sha256": sha256(candidate),
        "candidate_path_already_occupied": occupied,
        "input_inventory_sha256": sha256(inventory_path.read_bytes()),
        "existing_proposal_files": sum(k.startswith("content/proposals/") for k in inventory),
        "python_version": sys.version,
        "argv": ["python3", "-I", VALIDATOR, CANDIDATE],
        "validator_executed": False,
        "validator_exit": None,
        "format_and_duplicate_check_passed": None,
        "community_eligibility_assessed": False,
        "community_approval_assessed": False,
        "canonical_submission_or_acceptance": False,
    }
    receipt_path = output / "check-receipt.json"
    write_json(receipt_path, receipt)
    if occupied:
        raise ValueError("Proposed filename already exists in the pinned upstream checkout")
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(candidate)
    with (output / "validator.stdout").open("wb") as stdout, (output / "validator.stderr").open("wb") as stderr:
        result = subprocess.run([sys.executable, "-I", VALIDATOR, CANDIDATE], cwd=canonical,
                                stdout=stdout, stderr=stderr, check=False)
    (output / "validator.exit").write_text(f"{result.returncode}\n", encoding="ascii")
    receipt.update(validator_executed=True, validator_exit=result.returncode,
                   format_and_duplicate_check_passed=result.returncode == 0)
    write_json(receipt_path, receipt)
    return result.returncode


if __name__ == "__main__":
    sys.exit(run(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), sys.argv[3]))
