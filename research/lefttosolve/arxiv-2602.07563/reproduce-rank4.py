"""Reproduce the archived rank-four arithmetic without changing any archived files."""
import hashlib
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ARCHIVE = Path(__file__).resolve().parent


def digest(data):
    return hashlib.sha256(data).hexdigest()


def read_json(path):
    return json.loads(path.read_text())


def run(script):
    return subprocess.run(
        [sys.executable, str(script)],
        cwd=script.parent,
        stdout=subprocess.PIPE,
        check=True,
    ).stdout


def main():
    with tempfile.TemporaryDirectory(prefix="rank4-reproduction-", dir=ARCHIVE) as working:
        tree = Path(working)
        algebra = tree / "wastlund-rank4"
        independent = tree / "wastlund-spectral"
        bernstein = tree / "wastlund-independent-review"
        generated = tree / "wastlund-owner" / "lean"
        for folder in (algebra, independent, bernstein, generated):
            folder.mkdir(parents=True)
        receipts = {
            "check_rank4_bridge.py": "SYMBOLIC_RECEIPT.json",
            "check_real_radius.py": "WIDENED_CERTIFICATE.json",
            "check_sharp_radius.py": "SHARP_RADIUS_RECEIPT.json",
        }
        for name in (*receipts, "generate_separator_table.py", "generate_table_identity.py"):
            shutil.copyfile(ARCHIVE / name, algebra / name)
        for name, reference in receipts.items():
            result = json.loads(run(algebra / name))
            assert result == read_json(ARCHIVE / reference), reference
            (algebra / reference).write_text(json.dumps(result, indent=2) + "\n")
            print(f"Reproduced {reference}", flush=True)

        name = "review_rank4_widened.py"
        shutil.copyfile(ARCHIVE / name, independent / name)
        assert json.loads(run(independent / name)) == read_json(ARCHIVE / "rank4-widened-independent.json")
        print("Reproduced the independent 343-point rational interpolation and the Hurwitz checks", flush=True)
        name = "check-sharp-separator.py"
        shutil.copyfile(ARCHIVE / name, bernstein / name)
        print(run(bernstein / name).decode().strip(), flush=True)

        run(algebra / "generate_separator_table.py")
        run(algebra / "generate_table_identity.py")
        table = read_json(algebra / "SEPARATOR_RECEIPT.json")
        assert table == read_json(ARCHIVE / "SEPARATOR_RECEIPT.json")
        assert digest((generated / "RankFourTable.lean").read_bytes()) == table["lean_candidate_sha256"]
        for module in ("RankFourTable.lean", "RankFourTableIdentity.lean"):
            frozen = ARCHIVE / "lean" / module
            if frozen.exists():
                assert (generated / module).read_bytes() == frozen.read_bytes(), module
        print("Regenerated both Lean sources and checked the 49 exact integer certificates", flush=True)


if __name__ == "__main__":
    main()
