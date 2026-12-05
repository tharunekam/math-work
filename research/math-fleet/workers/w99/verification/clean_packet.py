"""Validate the two official receipts and assemble the 43-and-47 publication packet."""
import argparse
import hashlib
import io
import json
from pathlib import Path
from zipfile import ZipFile


def build(worker, archive, expected_digest, output):
    area = worker / "six47after43"
    packet = area / "submission"
    evidence = json.loads((packet / "release-evidence.json").read_text())
    clean = json.loads((packet / "clean.json").read_text())
    path = clean["path"]
    target = Path(path).stem
    proof = (area / "candidate" / Path(path).name).read_bytes()
    raw = archive.read_bytes()
    if hashlib.sha256(raw).hexdigest() != expected_digest:
        raise ValueError("Clean receipt ZIP differs from GitHub's artifact digest")
    digest = hashlib.sha256(proof).hexdigest()
    if digest != clean["sha256"] or clean["changed_paths"] != ["A\t" + path]:
        raise ValueError("Source differs from the clean one-file manifest")
    first = area / "verification" / str(evidence["initial_run"])
    verdict = json.loads((first / "verdict.json").read_text())
    def accepted(v):
        return (v.get("verdict") == "accepted" and v.get("problem") == target
                and v.get("theorem") == "OMA.solution" and v.get("file") == path
                and v.get("errors") == [])
    if not accepted(verdict) or (first / "exit").read_text().strip() != "0":
        raise ValueError("Missing initial registered acceptance")
    if (first / "input.sha256").read_text().split()[0] != digest:
        raise ValueError("Initial acceptance used a different source")
    with ZipFile(io.BytesIO(raw)) as z:
        def field(name):
            return z.read(name).decode().strip()
        final = json.loads(z.read("verdict.json"))
        fields = {"clean-submission-commit": clean["head"], "clean-submission-tree": clean["tree"],
                  "canonical-commit": clean["base"], "evidence-commit": evidence["evidence_commit"],
                  "formal-commit": (first/"formal-commit").read_text().strip(), "exit": "0"}
        if not accepted(final) or verdict["target"] != final["target"] or verdict["prerequisite"] != final["prerequisite"]:
            raise ValueError("Clean acceptance, target or prerequisite differs")
        if any(field(k) != value for k, value in fields.items()):
            raise ValueError("Clean run metadata differs from the archived branch")
        if field("input.sha256").split() != [digest, "canonical/" + path]:
            raise ValueError("Clean checker input differs")
        if (evidence["fork_tree"] != clean["tree"] or evidence["clean_base"] != clean["base"]
                or evidence["clean_head"] != clean["head"]):
            raise ValueError("Fork and clean replay represent different trees")
        output.mkdir(parents=True, exist_ok=True)
        (output/"receipt.zip").write_bytes(raw)
        (output/"verdict.json").write_bytes(z.read("verdict.json"))
        result = dict(status="CLEAN_KERNEL_ACCEPTED", registered_target=final["target"],
                      prerequisite=final["prerequisite"], path=path, input_sha256=digest,
                      receipt_sha256=expected_digest, initial_run=evidence["initial_run"],
                      clean_run=evidence["worker_run"], clean_commit=clean["head"],
                      canonical_base=clean["base"], tree=clean["tree"],
                      fork_commit=evidence["fork_commit_same_tree"],
                      lean=field("lean-version"), formal=field("formal-commit"))
        (output/"verified.json").write_text(json.dumps(result,indent=2)+"\n")
    return result


if __name__ == "__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("archive", type=Path)
    cli.add_argument("sha256", help="Artifact digest reported independently by GitHub")
    cli.add_argument("output", type=Path)
    args=cli.parse_args()
    print(json.dumps(build(Path(__file__).resolve().parent.parent,args.archive,args.sha256,args.output)))
