"""Assemble the complete standalone registered proposition from concrete originals."""
import hashlib
import json
from pathlib import Path
import re


folder = Path(__file__).resolve().parent
repo = folder.parents[1]
coin = folder.parent
canonical = coin / "prior/statements/mo-489584.lean"
archive = coin / "prior/ConditionalClassification.lean"
endgame = folder / "FiniteEndgameIntegration.lean"
profile = coin / "profile/ProfileCore.lean"
files = [
    endgame, profile,
    folder / "ProfileWordContradiction.lean", folder / "RegisteredRootSuffix.lean",
]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def check_aggregate_input(path, manifest_path):
    manifest = json.loads(manifest_path.read_bytes())
    if manifest["sha256"] != digest(path.read_bytes()):
        raise ValueError(f"{path.name} and its component manifest disagree")


def main():
    check_aggregate_input(endgame, folder / "FiniteEndgameIntegration-manifest.json")
    check_aggregate_input(profile, coin / "profile/ProfileCore-manifest.json")
    for suffix in ("FactorialWordLowerSuffix.lean", "WordAsymptoticSuffix.lean"):
        if (coin / "counting" / suffix).read_bytes() not in endgame.read_bytes():
            raise ValueError(f"The finite endgame is missing current {suffix}")
    prefix = b"import Mathlib\n\n" + archive.read_bytes()
    if not endgame.read_bytes().startswith(prefix):
        raise ValueError("The common archived source does not prefix the finite endgame")
    if not profile.read_bytes().startswith(prefix):
        raise ValueError("The profile no longer has the identical common archived prefix")
    required = canonical.read_bytes().split(b"theorem main :", 1)[1].split(b" := by", 1)[0]
    supplied = files[-1].read_bytes().split(b"theorem proof :", 1)[1].split(b" := by", 1)[0]
    if supplied != required:
        raise ValueError("The final proposition differs from the registered statement")
    parts = []
    sources = []
    lineno = 1
    for path in files:
        source = path.read_bytes()
        fragment = source[len(prefix):] if path == profile else source
        if not fragment.endswith(b"\n"):
            raise ValueError(f"{path.name} lacks its terminal newline")
        if path != endgame and re.search(rb"^import\s+", fragment, re.MULTILINE):
            raise ValueError(f"{path.name} unexpectedly imports a module")
        length = fragment.count(b"\n")
        sources.append({"source": str(path.relative_to(repo)), "source_sha256": digest(source),
                        "fragment_sha256": digest(fragment), "omitted_initial_bytes": len(source)-len(fragment),
                        "first_line": lineno, "last_line": lineno+length-1})
        parts.append(fragment)
        lineno += length
    combined = b"".join(parts)
    if combined.count(archive.read_bytes()) != 1:
        raise ValueError("Common archived definitions must occur exactly once")
    reports = [s.decode() for s in re.findall(rb"^#print axioms ([\w.]+)$", combined, re.MULTILINE)]
    if len(reports) != len(set(reports)) or reports[-1] != "OMA.proof":
        raise ValueError("Duplicate axiom report or missing final OMA.proof audit")
    if re.search(rb"^\s*(?:sorry|admit|axiom\s+\w+|native_decide)\s*(?:$|--)", combined, re.MULTILINE):
        raise ValueError("Uncertified declaration or proof tactic present")
    output = folder / "RegisteredMO489584.lean"
    manifest = {"path": str(output.relative_to(repo)), "sha256": digest(combined),
                "bytes": len(combined), "lines": combined.count(b"\n"), "pieces": sources,
                "canonical_source_sha256": digest(canonical.read_bytes()),
                "canonical_proposition_sha256": digest(required), "archive_sha256": digest(archive.read_bytes()),
                "assembly": "Concatenate whole inputs except the profile's duplicate import and identical archived prefix.",
                "assembler_sha256": digest(Path(__file__).read_bytes()), "print_axioms": reports,
                "status": "Frozen checker input. The manifest does not constitute an acceptance receipt."}
    output.write_bytes(combined)
    (folder / "RegisteredMO489584-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(manifest["sha256"], manifest["bytes"], manifest["lines"], len(reports))


if __name__ == "__main__":
    main()
