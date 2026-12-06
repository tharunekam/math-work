"""Assemble the exact prime61 H2 from the verified native boundary4922 artifact."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from priority_evidence import check_root

SOURCE_PIN = "23307f8a60e05ceb8b28e91917fa3fc503b493ca"
SOURCE_ROOT = "research/math-fleet/workers/w114/runs/20261205-erdos1052-43-certificate/development"
REFLECTION = "research/math-fleet/workers/w406/zero/frontier/reflection"
TARGET = "proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean"
PARENT_MODULE = "OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1"
ORIGINAL_BLOBS = {
    "LocalRule.lean": "468d2d17497423e785ad34b2b8ea81020e749443",
    "OneStep.lean": "99735ef4b06f73f404d91af3ddf705ce019c040a",
    "WitnessDerives.lean": "975272f4ea6e9f27f62ed26ba09bcb9688bdd224",
    "ZeroThree.lean": "82d732ecd5aeb21662f95f356ddbd4768f6779de",
}
WRAPPER = "theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by\n  change MathFleet.W114.HasWitness 43 113 0 1073741824 {13,43,47,61,113}\n  have derived : MathFleet.W114.Derives 43 113 0 1073741824\n      ([13,43,47,61,113] : List ℕ).toFinset :=\n    MathFleet.W114.ZeroThree.derive_of_valid\n      (by decide) (by decide) MathFleet.W406.Certified.Boundary4922\n  have factors : ([13,43,47,61,113] : List ℕ).toFinset =\n      ({13,43,47,61,113} : Finset ℕ) := by decide\n  exact factors ▸ MathFleet.W114.derives_hasWitness derived\n"


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def original(repo, path, expected_blob=None):
    data = subprocess.run(
        ["git", "show", SOURCE_PIN + ":" + path],
        cwd=repo, capture_output=True, check=True
    ).stdout
    if expected_blob:
        blob = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
        if blob != expected_blob:
            raise ValueError("original source blob mismatch for " + path)
    return data.decode()


def body(text):
    return "\n".join(
        line for line in text.splitlines()
        if not line.startswith("import ") and not line.startswith("#print axioms ")
    ).strip() + "\n"


def read_matrix_evidence(results):
    if (results / "source-commit").read_text().strip() != SOURCE_PIN:
        raise ValueError("native source revision mismatch")
    verified = json.loads((results / "verified-roots.json").read_text())
    rows = [row for row in verified if row["root"] == 4922]
    if len(rows) != 1 or rows[0]["exit"] != 0:
        raise ValueError("boundary4922 has no successful native receipt")
    if rows[0]["theorem"] != "MathFleet.W406.Certified.Boundary4922":
        raise ValueError("unexpected boundary theorem")
    if not set(rows[0]["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}:
        raise ValueError("native boundary has an unsupported axiom")
    if (results / "logs/Boundary4922.exit").read_text().strip() != "0":
        raise ValueError("boundary kernel command failed")
    hashes = {}
    for line in (results / "files.sha256").read_text().splitlines():
        digest, path = line.split(maxsplit=1)
        hashes[path.removeprefix("native/")] = digest

    return rows[0], hashes


def build(repo, native, results, output):
    priority = (results / "receipt.json").is_file()
    if priority:
        row, hashes = check_root(json.loads((results / "receipt.json").read_text()))
    else:
        row, hashes = read_matrix_evidence(results)

    def checked(path):
        data = (native / path).read_bytes()
        if sha256(data) != hashes.get(path):
            raise ValueError("native source hash mismatch for " + path)
        return data.decode()

    sources = {
        name: original(repo, SOURCE_ROOT + "/" + name, blob)
        for name, blob in ORIGINAL_BLOBS.items()
    }
    bridge = original(repo, REFLECTION + "/VerifiedCut.lean")
    section = sources["ZeroThree.lean"]
    section = section[section.index("private def primList"):section.index("private lemma prim_eq")]
    section = re.sub(r"\blemma\b", "theorem", section)
    expected_checker = (
        'import Init\n\nlocal notation "ℕ" => Nat\n\nnamespace MathFleet.W114.ZeroThree\n\n' +
        section + "\n" + bridge
    )
    if checked("MathFleet/W114/ZeroThree.lean") != expected_checker:
        raise ValueError("native checker differs from the exact original checker and typed cut bridge")
    pieces = []
    source_inventory = []
    for path in sorted((native / "MathFleet/W406/Certified").glob("Boundary4922Block*.lean")):
        name = path.relative_to(native).as_posix()
        pieces.append(body(checked(name)))
        source_inventory.append({"path": name, "sha256": hashes[name]})
        if not priority and (results / "logs" / (path.stem + ".exit")).read_text().strip() != "0":
            raise ValueError("a boundary module did not compile")
    if not pieces:
        raise ValueError("missing native boundary modules")
    root_path = "MathFleet/W406/Certified/Boundary4922.lean"
    root = checked(root_path)
    exact_type = "theorem Boundary4922 : Valid 43 113 1073741824 [13,43,47,61,113]"
    if exact_type not in root:
        raise ValueError("boundary root state differs from the explicit H2")
    pieces.append(body(root))
    source_inventory.append({"path": root_path, "sha256": hashes[root_path]})
    cut_body = bridge[bridge.index("structure VerifiedCut"):bridge.index("#print axioms")]
    header = (
        "import " + PARENT_MODULE + "\nimport Mathlib\n\n"
        "/-!\n# The exact prime61-113 successor witness\n\n"
        "W43 and W36 supplied the original trace. W114 supplied the local witness\n"
        "relation and adapted Julian Ibarz's zero-three checker. W406 constructs\n"
        "the adaptive prices and packages the checked boundary with typed cuts.\n"
        "The original attributions and generic soundness proof follow below.\n-/\n\n"
    )
    text = header + "\n".join(body(source) for source in sources.values())
    text += "\nnamespace MathFleet.W114.ZeroThree\n\n" + cut_body
    text += "\nend MathFleet.W114.ZeroThree\n\n" + "\n".join(pieces) + "\n" + WRAPPER
    data = text.encode()
    if len(data) > 524288:
        raise ValueError("assembled source exceeds the stock per-file size limit")
    destination = output / TARGET
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(data)
    manifest = {
        "status": "ASSEMBLED_FOR_STOCK_CHECK", "target": TARGET,
        "source_commit": SOURCE_PIN, "original_blobs": ORIGINAL_BLOBS,
        "native_boundary": row, "native_sources": source_inventory,
        "target_bytes": len(data), "target_sha256": sha256(data),
        "target_git_blob": hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest(),
        "remaining_verification": "Canonical stock compilation and final OMA.solution axiom audit.",
    }
    (output / "root4922-assembly.json").write_text(json.dumps(manifest, indent=2) + "\n")
    return manifest


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path)
    parser.add_argument("native", type=Path)
    parser.add_argument("results", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    print(json.dumps(build(args.repo, args.native, args.results, args.output), indent=2))
