"""Run the nine ordinary Komjath construction modules against the upstream compiler pin."""
import argparse
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", required=True, type=Path)
    parser.add_argument("--workdir", required=True, type=Path)
    parser.add_argument("--receipts", required=True, type=Path)
    parser.add_argument("--jobs", type=int, default=1, choices=range(1, 5))
    args = parser.parse_args()
    manifest_path = Path(__file__).with_name("manifest.json").resolve()
    manifest = json.loads(manifest_path.read_bytes())
    pins = manifest["provenance"]
    head = subprocess.check_output(
        ["git", "-C", str(args.evidence), "rev-parse", "HEAD"], text=True
    ).strip()
    if head != pins["evidence_commit"]:
        raise ValueError(f"Unexpected evidence revision {head}")
    path = args.evidence.resolve() / pins["checker_path"]
    if sha256(path.read_bytes()).hexdigest() != pins["checker_sha256"]:
        raise ValueError("Checker source differs from pinned bytes")
    if sha256(Path(__file__).read_bytes()).hexdigest() != pins["launcher_sha256"]:
        raise ValueError("Replay launcher differs from pinned bytes")

    sys.dont_write_bytecode = True
    spec = importlib.util.spec_from_file_location("w868_hosted_checker", path)
    checker = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = checker
    spec.loader.exec_module(checker)
    get_metadata = checker.source_metadata
    rows = {row["sha256"]: row for row in manifest["modules"]}

    def metadata(data):
        result = get_metadata(data)
        row = rows[sha256(data).hexdigest()]
        namespace = row.get("audit_namespace")
        if namespace:
            lines = checker.lean_code(data.decode("utf-8")).splitlines()
            if lines.count(f"namespace {namespace}") != 1:
                raise ValueError(f"Missing unique audit namespace for {row['module']}")
            result["expected_declarations"] = [
                name if "." in name else f"{namespace}.{name}"
                for name in result["expected_declarations"]
            ]
        return result

    checker.source_metadata = metadata
    os.environ.setdefault("LEAN_NUM_THREADS", "1")
    os.environ.setdefault("RAYON_NUM_THREADS", "1")
    sys.argv = [
        str(path), "--evidence", str(args.evidence), "--workdir", str(args.workdir),
        "--receipts", str(args.receipts), "--jobs", str(args.jobs),
        "--manifest", str(manifest_path),
    ]
    return checker.main()


if __name__ == "__main__":
    raise SystemExit(main())
