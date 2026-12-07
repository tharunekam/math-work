"""Replay each explicit sparse-nine terminal in the real plane, including its membership theorem."""
import hashlib
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
from check_compiled_sources import compile_files

BASE = "6e8fa2541f4853486857130c5bc82f5bd4694909"
PREFIX = Path("research/math-fleet/workers/w50/runs/20261204-erdos132/certificates")
SOURCE_HASHES = {"SparseNineTerminalCore.lean":"e42fcb945911734679c63974e9e2e8fd4b598e42b1b9c70b38012750bd86a159","SparseCircleRestriction.lean":"a099de50f569c08dd8caab76565132fd9224d17c83e97b69c52386fc61cb01ca","SparseTerminalGeometry.lean":"91c6e339bdedebe7498302a32a8afaee268e061cfb245456c3e6fd999841a2ab","SparseAllNineTerminals.lean":"ddb992c2bbb646ae097763682f74861b6d54dcab127eb32317df2d5b135f616f","SparseAllTerminalGeometry.lean":"7c7810fa133ecded67135104479aa947983628a76a8e5f1378f5e52fb91f63a2"}

def main():
    workspace = Path(os.environ["GITHUB_WORKSPACE"])
    source_bank = workspace / "evidence"
    assert subprocess.check_output(["git", "-C", str(source_bank), "rev-parse", "HEAD"], text=True).strip() == BASE
    archives = source_bank / PREFIX
    sys.path.insert(0, str(archives))
    from assemble_nine_ten import restore
    spec = json.loads((archives / "nine-ten-checked-release.json").read_bytes())
    banks = [r for r in spec["artifacts"] if r["name"] in {"w50-early-six-objects", "w50-realized-six-geometry", "six-index-deps"}]
    assert len(banks) == 3
    checking = Path(os.environ["RUNNER_TEMP"]) / "sparse-nine-physical"
    checking.mkdir()
    with TemporaryDirectory(dir=checking) as tmp:
        verified_imports = [restore(record, checking / record["name"], Path(tmp)) for record in banks]
    if not any((folder / "AllActualExclusions.olean").is_file() for folder in verified_imports):
        raise RuntimeError("the early physical closure is missing AllActualExclusions")
    driver = Path(__file__).resolve().parent
    archive = driver / "five-colour/sparse-nine"
    sources = checking / "sources"
    sources.mkdir()
    subprocess.run([sys.executable, str(archive/"emit_sparse_nine_terminals.py"), str(archive/"terminal-witnesses.jsonl.gz.hex"), str(sources), "0", "131"], check=True)
    header = "module\npublic import SparseNineTerminalCore\npublic section\n"
    parts = [header]
    for i in range(131):
        raw = (sources / f"SparseTerminalPage{i}.lean").read_text()
        assert raw.startswith(header)
        parts.append(raw[len(header):])
    imports, body = (archive/"SparseAllNineTerminals.lean").read_text().split("public section\n", 1)
    assert imports.splitlines()[1:] == [f"public import SparseTerminalPage{i}" for i in range(131)]
    parts.append(body)
    (sources/"SparseAllNineTerminals.lean").write_text("\n".join(parts))
    names = ["SparseNineTerminalCore", "SparseCircleRestriction", "SparseTerminalGeometry", "SparseAllNineTerminals", "SparseAllTerminalGeometry"]
    for name in names:
        if name == "SparseAllNineTerminals": continue
        folder = driver / "five-colour/sparse-nine-ablation" if name == "SparseCircleRestriction" else archive
        shutil.copyfile(folder / (name+".lean"), sources / (name+".lean"))
    prior = [Path(x).resolve() for x in os.environ["LEAN_PATH"].split(os.pathsep) if x]
    output = workspace / "sparse-physical-verdict"
    compile_files(shutil.which("lean"), sources, [*verified_imports, *prior], output, SOURCE_HASHES, names)
    for name in names: shutil.copyfile(sources/(name+".lean"), output/(name+".lean"))
    final = json.loads((output/"SparseAllTerminalGeometry.checked.json").read_bytes())
    assert "'Erdos132.SparseNineTerminals.Physical.all_impossible' depends on axioms:" in final["stdout"]
    bundle = {"providers":banks,"sources":SOURCE_HASHES,"raw_terminal_rows":4176,"final":final}
    (output/"sparse-physical.json").write_text(json.dumps(bundle,indent=2)+"\n")
if __name__ == "__main__": main()
