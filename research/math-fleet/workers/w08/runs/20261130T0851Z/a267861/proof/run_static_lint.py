#!/usr/bin/env python3
"""Run the unchanged repository lint against exact pinned blobs, without Lean."""
from pathlib import Path
import fcntl
import hashlib
import json
import os
import subprocess
import tempfile

OUT = Path(__file__).resolve().parent
BASE = OUT.parent
REPO = BASE / "open-math-agents"
STATEMENT_SOURCE_COMMIT = "928164636c735a5132ef08cec16ae0d8703d8386"
BLOBS = {
    "tools/lint.py": "914bb07844255fbc60d56444be5cb9542ddf0823",
    "data/catalog.json": "dfdf3b5d704e110e83e6559721093cfcd7b338d3",
    "data/extra.json": "59b2553869490d189666e27e2829ef474745ade8",
    "data/extra2.json": "a33e4e9b343c96ce37932644722ab4da95956c77",
    "data/placeholders.json": "c7e3a90b0b2fa2534c58799709dbd2416c98ab3a",
    "data/status_overrides.json": "41be8c8dbcb8954f83ae1a36462ad249d0b4c0af",
    "data/settled_elsewhere.json": "cabf204aaebe4ec5dbc3b9f1e4932df69854ef94",
    "data/elsewhere_cleared.json": "0fc9616405960659130060bbc44787c10025eef9",
    "reductions/oeis-a267861.R1.lean": "4d38beda0ec0541fc844319e9b2cdffd5c7787d3",
    "statements/oeis-a267861.lean": "538ae6dfd9aeca1d9673fa40b5088e7de5a2a5b8",
}


def main():
    command = ["python3", "-I", "tools/lint.py", "proofs/oeis-a267861.R1.H1.lean", "data/catalog.json"]
    descriptors = []
    try:
        with tempfile.TemporaryDirectory(prefix="a267861-lint-", dir=BASE) as temp:
            stage = Path(temp)
            for path, blob in BLOBS.items():
                if path.startswith("reductions/"):
                    raw = (OUT / "pinned_reduction.lean").read_bytes()
                elif path.startswith("statements/"):
                    raw = (OUT / "pinned_statement.lean").read_bytes()
                else:
                    raw = subprocess.check_output(["git", "--no-lazy-fetch", "cat-file", "blob", blob], cwd=REPO)
                actual = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
                assert actual == blob, (path, actual, blob)
                destination = stage / path
                destination.parent.mkdir(parents=True, exist_ok=True)
                if path.startswith("data/"):
                    fd = os.memfd_create("a267861-static-data", os.MFD_ALLOW_SEALING)
                    descriptors.append(fd)
                    with os.fdopen(os.dup(fd), "wb") as handle:
                        handle.write(raw)
                    os.lseek(fd, 0, os.SEEK_SET)
                    # Linux fcntl.h: ADD_SEALS=1024+9; GET_SEALS=1024+10.
                    # The four seals forbid writes, growth, shrinkage and further seal changes.
                    fcntl.fcntl(fd, getattr(fcntl, "F_ADD_SEALS", 1033), 0x000F)
                    assert fcntl.fcntl(fd, getattr(fcntl, "F_GET_SEALS", 1034)) == 0x000F
                    destination.symlink_to("/proc/self/fd/" + str(fd))
                else:
                    destination.write_bytes(raw)
            proof = (OUT / "proof.lean").read_bytes()
            assert hashlib.sha256(proof).hexdigest() == "ec766b9c6608b2346b7934db1af64f298faf56053679c0a325261043244e5cdd"
            target = stage / "proofs/oeis-a267861.R1.H1.lean"
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(proof)
            result = subprocess.run(command, cwd=stage, pass_fds=descriptors, text=True, capture_output=True)
            lint = json.loads(result.stdout)
            assert result.returncode == 0 and lint["ok"] is True, (result.returncode, lint, result.stderr)
            assert lint["target"] == "OMA.R_oeis_a267861_R1.H1"
            assert lint["theorem"] == "OMA.solution"
            (OUT / "LINT.json").write_text(result.stdout)
            binding = {
                "command": command,
                "exit_code": result.returncode,
                "stderr": result.stderr,
                "checker_git_blob": BLOBS["tools/lint.py"],
                "checker_and_catalog_source_commit": STATEMENT_SOURCE_COMMIT,
                "statement_source_commit": STATEMENT_SOURCE_COMMIT,
                "reduction_source_commit": STATEMENT_SOURCE_COMMIT,
                "staged_file_git_blobs": BLOBS,
                "proof_sha256": hashlib.sha256(proof).hexdigest(),
                "scope": "Unmodified current static lint against exact admitted source/data blobs; no Lean invocation.",
                "current_checker_binding": "Controller-authenticated bounded deltas from a2e84e16313577c6f3c368337a65aff55477d991 to 928164636c735a5132ef08cec16ae0d8703d8386 add only four other accepted proof leaves, leaving exact sources, official checker and catalogue/admission data unchanged.",
                "staging_transport": "Exact complete data blobs supplied through sealed anonymous memory files exposed at their ordinary relative data paths; checker, prerequisites and proof staged as regular files. This avoids duplicating 16 MB on the nearly full workspace disk. No checker or data content was modified.",
                "temporary_staging_removed": True,
                "unrelated_mathoverflow_archive_omitted": True,
            }
            (OUT / "LINT_BINDING.json").write_text(json.dumps(binding, indent=2) + "\n")
            print(json.dumps(lint, indent=2))
    finally:
        for fd in descriptors:
            os.close(fd)


if __name__ == "__main__":
    main()
