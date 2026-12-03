"""Build the explicit, workspace-shaped research checkpoint; no network operations."""
import hashlib
import json
from pathlib import Path
import re
import zipfile

ROOT = Path(__file__).resolve().parent.parent
ROUND = ROOT / "math_resume_round3"
ALLOWED_DIRS = (
    "critical", "uniform", "independent_review", "finite_cover", "lean_review",
    "review", "integration", "verification", "context", "next_minimum",
)
EXTENSIONS = {".md", ".json", ".py", ".lean", ".yml", ".log", ".cpp", ".sh", ".txt", ".sha256", ".zip"}
DEPS = [
    "math_resume_round2/analysis/UNIFORM_OPTIMAL_COVER.md",
    "math_resume_round2/analysis/ANALYSIS_MANIFEST.json",
    "math_resume_round2/analysis/BICLIQUE_DELETION.md",
    "math_resume_round2/analysis/TWISTED_GLUE_TRANSFER.md",
    "math_resume_round2/review/color_cover_46364122039/environment.json",
    "math_resume_round2/review/color_cover_46364122039/color-cover/source.lean",
    "math_resume_round2/review/color_cover_46364122039/color-cover/guard.lean",
    "math_resume_round2/review/normalized_closed/REVIEW.json",
    "math_resume_round2/review/normalized_closed/REVIEW.md",
    "math_resume_round2/lean/combined/PREFLIGHT.json",
    "math_runtime_path/tools/frozen_verifier.py",
    "math_resume_erdos1013/remaining_core/next_step/witness_22.json",
    "math_resume_erdos1013/remaining_core/next_step/COLOR_COVER.md",
    "math_resume_erdos1013/remaining_core/cover_bounds/DENSITY_OF_SMALL_OVERHEAD.md",
    "math_resume_erdos1013/review/WITNESS_22_INDEPENDENT.json",
]


def included_files():
    selected = {ROUND / name for name in ("REPORT.md", "NEXT.md", "VERIFICATION.json", "package_checkpoint.py")}
    selected.add(ROUND / "coordination/ACQUISITION_RECEIPT.json")
    for directory in ALLOWED_DIRS:
        for path in (ROUND / directory).rglob("*"):
            if not path.is_file() or "__pycache__" in path.parts or path.name.endswith("_tmp.json"):
                continue
            if path.suffix in EXTENSIONS or path.name == "SHA256SUMS":
                selected.add(path)
    selected.update(ROOT / path for path in DEPS)
    review = json.loads((ROOT / "math_resume_round2/review/normalized_closed/REVIEW.json").read_text())
    selected.update(ROOT / "math_resume_round2/lean/combined/owner" / path for path in review["candidate_files"])
    for path in selected:
        assert path.is_file() and not path.is_symlink(), path
        assert path.resolve().is_relative_to(ROOT)
    return sorted(selected)


def identities(paths):
    rows = []
    for path in paths:
        raw = path.read_bytes()
        rel = str(path.relative_to(ROOT))
        if path.suffix != ".zip":
            text = raw.decode("utf-8")
            assert not re.search(r"https://[^\s\"<>]*(?:[?&](?:sig|X-Amz-Signature|se)=)", text, re.I), rel
            assert not re.search(r"(?:gh[pousr]_[A-Za-z0-9]{30,}|github_pat_[A-Za-z0-9_]{30,}|-----BEGIN (?:RSA |OPENSSH |EC )?PRIVATE KEY-----)", text), rel
        rows.append({"path": rel, "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
                     "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()})
    return rows


def main():
    paths = included_files()
    rows = identities(paths)
    manifest = {
        "repository": "tharunekam/open-math-agents",
        "scope": "Thirty kernel-checked research lemmas and independently reviewed mathematical continuation; R2.H2 remains open.",
        "new_kernel_theorems": 30,
        "new_independent_guards": 30,
        "actual_named_axiom_reports": 60,
        "full_parent_solved": False,
        "manifest_excludes_its_own_hash": True,
        "files": rows,
    }
    mp = ROUND / "READY_FILES.json"
    mp.write_text(json.dumps(manifest, indent=2) + "\n")
    target = ROOT / "open_math_agents_round3_checkpoint.zip"
    with zipfile.ZipFile(target, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as out:
        for path in [*paths, mp]:
            info = zipfile.ZipInfo(str(path.relative_to(ROOT)), date_time=(2026, 11, 30, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            out.writestr(info, path.read_bytes())
    with zipfile.ZipFile(target) as archive:
        assert archive.testzip() is None
        assert set(archive.namelist()) == {row["path"] for row in rows} | {str(mp.relative_to(ROOT))}
        for row in rows:
            raw = archive.read(row["path"])
            assert len(raw) == row["bytes"] and hashlib.sha256(raw).hexdigest() == row["sha256"]
    receipt = {"archive": target.name, "bytes": target.stat().st_size,
               "sha256": hashlib.sha256(target.read_bytes()).hexdigest(), "entries": len(rows) + 1,
               "all_entry_hashes_verified": True,
               "manifest_sha256": hashlib.sha256(mp.read_bytes()).hexdigest()}
    (ROOT / "open_math_agents_round3_package.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
