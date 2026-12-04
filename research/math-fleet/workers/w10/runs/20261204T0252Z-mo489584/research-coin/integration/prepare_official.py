"""Replace the local canonical definitions by the distribution's registered import."""
from hashlib import sha256
from pathlib import Path
import json

folder = Path(__file__).resolve().parent
standalone_path = folder / "RegisteredMO489584.lean"
canonical_path = folder.parent / "prior/statements/mo-489584.lean"
output_path = folder / "OfficialProof.lean"


def digest(data):
    return sha256(data).hexdigest()


def main():
    data = standalone_path.read_bytes()
    manifest = json.loads((folder / "RegisteredMO489584-manifest.json").read_bytes())
    if digest(data) != manifest["sha256"]:
        raise ValueError("Standalone source differs from its bound manifest")
    canonical = canonical_path.read_bytes()
    begin = b"namespace OMA.S_mo_489584\n"
    end = b"end OMA.S_mo_489584\n"
    start_pos = data.index(begin)
    end_pos = data.index(end, start_pos) + len(end)
    definition_block = data[start_pos:end_pos]
    expected_defs = canonical.split(begin, 1)[1].split(b"theorem main :", 1)[0]
    if definition_block != begin + expected_defs + end:
        raise ValueError("The removed canonical definitions differ from their registered source")
    required_import = b"import OMAStatements.S_mo_489584\n"
    if required_import in data or data.count(definition_block) != 1:
        raise ValueError("Expected one local definition block and no existing registered import")
    if not data.startswith(b"import Mathlib\n"):
        raise ValueError("No stable heading for the registered import")
    import_at = len(b"import Mathlib\n")
    output = (data[:import_at] + required_import + data[import_at:start_pos] + data[end_pos:])
    if output.count(required_import) != 1 or definition_block in output:
        raise ValueError("Canonical definition replacement incomplete")
    output_path.write_bytes(output)
    conversion = {"source": standalone_path.name, "source_sha256": digest(data),
                  "artifact": output_path.name, "official_path": "proofs/mo-489584.lean",
                  "sha256": digest(output), "bytes": len(output),
                  "removed_block_sha256": digest(definition_block),
                  "registered_statement_source_sha256": digest(canonical),
                  "import_added": required_import.decode().strip(),
                  "untouched_suffix_bytes": len(data)-end_pos,
                  "untouched_suffix_sha256": digest(data[end_pos:]),
                  "root": "OMA.proof", "canonical_proposition_sha256": manifest["canonical_proposition_sha256"],
                  "helper_bodies_and_root_unchanged": True,
                  "converter_sha256": digest(Path(__file__).read_bytes()),
                  "status": "Candidate for the official checker, without any checker receipt."}
    (folder / "OFFICIAL_CONVERSION.json").write_text(json.dumps(conversion, indent=2) + "\n")
    print(conversion["sha256"], conversion["bytes"], conversion["untouched_suffix_bytes"])


if __name__ == "__main__":
    main()
