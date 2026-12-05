"""Verify module identity, imports, compiler process results and the final axiom list."""
import argparse
import base64
import gzip
import hashlib
import json
from pathlib import Path
import re


def sha(data):
    return hashlib.sha256(data).hexdigest()


def verify(root, through):
    project = root / "bounded"
    names = (project / "order.txt").read_text().splitlines()
    names = names[:names.index(through) + 1]
    expected = {}
    selected = []
    for i, name in enumerate(names):
        raw = (project / "receipts" / (name + ".json")).read_bytes()
        report = json.loads(raw)
        source = root / (name + ".lean") if i < 3 else project / (name + ".lean")
        assert report["module"] == name and report["exit"] == 0
        assert report["source_sha256"] == report["original_sha256"] == sha(source.read_bytes())
        assert report["explicit_core_import_substitution"] is False
        assert report["version"] == "Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)"
        assert report["stderr"] == "" and report["command"][1:] == ["--json", "-o", name + ".olean", name + ".lean"]
        ds = [json.loads(x) for x in report["stdout"].splitlines()]
        assert all(d["severity"] == "information" for d in ds)
        if name == "Sharpness":
            ax = [d["data"] for d in ds if "'W126Planar.sharpOnEveryLabel' depends on axioms:" in d["data"]]
            assert len(ax) == 1
            assert set(ax[0].split("[")[-1].split("]")[0].replace("\n", "").split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}
        imports = re.findall(r"^import ([A-Za-z0-9_.]+)$", source.read_text(), re.M)
        for module in imports:
            if module != "Lean":
                key = module + ".olean"
                assert key in expected and report["certified_inputs"][key] == expected[key]
        built = report["compiled_files_sha256"]
        assert built[name + ".lean"] == sha(source.read_bytes())
        key = name + ".olean"
        expected[key] = built[key]
        if name == through or (through == "Family0" and i < 3) or (through.startswith("Family") and (name.startswith("F" + through[-1]) or name == "Points" + through[-1])):
            selected.append((name, raw))
    selected_names = [name for name, _ in selected]
    packed = json.dumps({name: json.loads(raw) for name, raw in selected}, separators=(",", ":"), sort_keys=True).encode()
    return dict(status="KERNEL_ACCEPTED", through=through, checked_module_count=len(names), recorded_modules=selected_names,
                lean=report["version"], command=report["command"], stdout=report["stdout"], stderr=report["stderr"],
                exit=report["exit"], source_sha256=report["source_sha256"], olean_sha256=expected[through+".olean"],
                upstream_base="c349c38bc0ef0c7c2ba8d955fbc491bd3182e26f", worker_sources="4bb3e610f155513a209840af074b6364e3b5491d",
                raw_receipts_json_sha256=sha(packed), raw_receipts_gzip_base64=base64.b64encode(gzip.compress(packed, mtime=0)).decode())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("through", choices=["Family0", "Family1", "Family2", "Family3", "Sharpness"])
    args = parser.parse_args()
    folder = Path(__file__).resolve().parent
    record = verify(folder, args.through)
    (folder / ("verified-" + args.through + ".json")).write_text(json.dumps(record, indent=2)+"\n")
    print(record["through"], record["checked_module_count"], len(record["recorded_modules"]), record["olean_sha256"])
