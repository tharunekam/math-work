"""Recover the exact completed spectrum objects and audit their mathematical aggregate."""

from pathlib import Path
import hashlib
import json
import re
import zipfile


root = Path(__file__).resolve().parent.parent
archive_path = root / "dense-spectrum-original.zip"
archive_sha256 = hashlib.sha256(archive_path.read_bytes()).hexdigest()
assert archive_sha256 == "2ce978b0f624d0bd474d4359754017e21d58be1de88dbafe471c4d59852deaa6"
build = root / "build"
records = []
with zipfile.ZipFile(archive_path) as archive:
    modules = sorted(name[:-6] for name in archive.namelist() if name.endswith(".olean"))
    assert len(modules) == 93
    for name in modules:
        source = archive.read(name + ".lean")
        obj = archive.read(name + ".olean")
        assert len(obj) >= 64
        for extension, data in [("lean", source), ("olean", obj)]:
            target = build / (name + "." + extension)
            if target.exists():
                assert target.read_bytes() == data, str(target)
            else:
                target.write_bytes(data)
            assert target.read_bytes() == data
        records.append({"module": name, "source_sha256": hashlib.sha256(source).hexdigest(),
                        "olean_sha256": hashlib.sha256(obj).hexdigest(), "olean_bytes": len(obj)})

    original = archive.read("DenseRightAll.lean").decode()
    first = original[:original.index("theorem distinct")]
    repaired = first + "\n#print axioms exact_entries\nend Erdos142Interval90.DenseRightSpectrum.Checked\n"
    (build / "DenseRightResults.lean").write_text(repaired)
    pages = [name for name in modules if name.startswith("DenseRightPage")]
    audit = "\n".join("import " + name for name in pages) + "\n\n"
    audit += "\n".join("#print axioms Erdos142Interval90.DenseRightSpectrum.Checked.page" + name[-4:] + "Exact" for name in pages) + "\n"
    (build / "DenseRightPageAudit.lean").write_text(audit)
    rows = []
    for name in pages:
        source = archive.read(name + ".lean").decode()
        rows.extend(tuple(map(int, match[:3])) + (list(map(int, match[3].split(","))) if match[3] else [],)
                    for match in re.findall(r"⟨(\d+),(\d+),(\d+),\[([0-9, ]*)\]⟩", source))
    assert len(rows) == 2894
    (root / "compact23-packed/spectrum-rows.json").write_text(json.dumps(rows, separators=(",", ":")) + "\n")

report = {
    "run": 47705347320,
    "job": 146258519239,
    "commit": "afaa22550b97ac63032f2a10f5b96afc83771980",
    "artifact": 16027821177,
    "archive_sha256": archive_sha256,
    "archive_bytes": archive_path.stat().st_size,
    "original_final_result": "DenseRightAll failed with out of memory. The original workflow has no accepted final receipt.",
    "completed_modules": records,
    "case_pages": len(pages),
    "case_rows": len(rows),
    "first_block_strictly_increasing": all(rows[i][0] < rows[i + 1][0] for i in range(2891)),
    "all_left_words_distinct": len({row[0] for row in rows}) == len(rows),
    "final_two_rows": rows[-2:],
    "new_audit": "DenseRightPageAudit and DenseRightResults await their actual strict kernel receipts.",
}
(root / "compact23-packed/spectrum-recovery.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps({key: value for key, value in report.items() if key != "completed_modules"}), flush=True)
