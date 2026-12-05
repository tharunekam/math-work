"""Test the archive verification and exact printed parent declaration on synthetic Lean propositions."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import zipfile

import verify_parent as parent

def write_zipped(path, files):
    with zipfile.ZipFile(path, "w") as z:
        for name, data in files.items():
            z.writestr(name, data)

def exercise(root):
    formal = root / "formal"
    formal.mkdir()
    receipt = root / "scratch"
    receipt.mkdir()
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    assert parent.LEAN_COMMIT in version
    light = parent.LIGHT_TYPE
    parent_type = parent.PARENT_TYPE
    (formal / "H1Complete.lean").write_text(
        "prelude\ninductive " + light + " : Prop where\n  | witness\n"
        "inductive " + parent_type + " : Prop where\n  | witness\n"
        "theorem W113Vega13.pentagonLightVega13 : " + light + " := " + light + ".witness\n")
    (formal / "W110Whole.lean").write_text(
        "prelude\nimport H1Complete\ntheorem W110Vega13.parent_of_pentagonLight (_ : " + light +
        ") : " + parent_type + " := " + parent_type + ".witness\n")
    src = Path(__file__).with_name("Vega13Weighted.lean")
    # Init imports are supplied by the genuine parent file. The two fixture modules replace its large dependencies.
    shutil.copyfile(src, formal / src.name)
    env = {**os.environ, "LEAN_PATH": str(formal)}
    logs = {}
    for mod in ("H1Complete", "W110Whole", "Vega13Weighted"):
        args = ["lean", "-j1", "-DautoImplicit=false", "-o", mod + ".olean", mod + ".lean"]
        logs[mod] = subprocess.check_output(args, cwd=formal, env=env, text=True, stderr=subprocess.STDOUT, timeout=180)
    assert parent.DECL in logs["Vega13Weighted"] and "does not depend on any axioms" in logs["Vega13Weighted"]
    bindings = parent.read(src.with_name("source-bindings.json"))
    files = {}
    rows = {}
    expected = {**parent.SOURCES, **{k: v["module_sha256"] for k, v in bindings.items()}}
    for module, original_source in expected.items():
        subdir = ".lake/build/lib/lean/" if module == parent.SHARE else ""
        name = "formal/" + subdir + module + ".olean"
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        if not path.is_file():
            path.write_bytes(("synthetic transport payload for " + module).encode())
        files[name] = parent.sha(path)
        rows[module] = {"source_sha256": original_source, "olean_sha256": files[name], "exit": 0}
    archive = root / "heavy-objects.tar.zst"
    subprocess.run(["tar", "--zstd", "-cf", str(archive), *sorted(files)], cwd=root, check=True)
    positive = {"fork": parent.FORK, "heavy_type": parent.HEAVY_TYPE, "parent_conditional_on": parent.LIGHT_TYPE,
                "reduction_sha256": parent.RED_SHA, "version": version,
                "axioms": {"W110Vega13.pentagonHeavy": [], "W110Vega13.parent_of_pentagonLight": []}}
    manifest = {"files": files, "archive": archive.name, "archive_sha256": parent.sha(archive), "fork": parent.FORK,
                "source_sha256": expected, "original_reduction": parent.RED_SHA,
                "original_children": [bindings["W110Child" + str(i)]["official_sha256"] for i in range(1,5)]}
    original = {"positive.json": json.dumps(positive), "compilation.json": json.dumps(rows),
                "heavy-object-manifest.json": json.dumps(manifest), archive.name: archive.read_bytes()}
    def replay(zfiles, destination):
        path = root / "fixture.zip"
        write_zipped(path, zfiles)
        with zipfile.ZipFile(path) as z:
            return parent.heavy_objects(z, bindings, destination, receipt)
    restored = root / "restored"
    assert replay(original, restored)["files"] == files
    assert replay(original, restored)["files"] == files
    controls = {
        "foreign axiom": {"positive.json": json.dumps({**positive, "axioms": {**positive["axioms"],
            "W110Vega13.pentagonHeavy": ["sorryAx"]}})},
        "changed compiled unit": {"compilation.json": json.dumps({**rows,
            "W110Whole": {**rows["W110Whole"], "olean_sha256": "0"*64}})},
        "different source": {"heavy-object-manifest.json": json.dumps({**manifest,
            "source_sha256": {**expected, "W110Whole": "0"*64}})},
        "foreign path": {"heavy-object-manifest.json": json.dumps({**manifest,
            "files": {**files, "../outside": "0"*64}})},
        "damaged archive": {archive.name: archive.read_bytes() + b"x"}}
    for name, changes in controls.items():
        try:
            replay({**original, **changes}, restored)
        except ValueError:
            continue
        raise AssertionError("fixture accepted " + name)
    (restored / "formal/W110Whole.olean").write_bytes(b"conflicting bytes")
    try:
        replay(original, restored)
    except ValueError as ex:
        assert "conflicting checked object" in str(ex)
    else:
        raise AssertionError("fixture accepted conflicting object")
    return {"scope": "unchanged parent Lean source with synthetic input propositions and a transport fixture",
            "mathematical_parent_verified": False, "lean": version, "parent_source_sha256": parent.sha(src),
            "fixture_parent_olean_sha256": parent.sha(formal / "Vega13Weighted.olean"),
            "fixture_parent_axiom_trace": logs["Vega13Weighted"].strip(), "original_inputs_replayed": False,
            "transport_units": len(files), "replayed_matching_files": True,
            "rejected": [*controls, "conflicting object"]}
if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        result = exercise(Path(tmp))
    print(json.dumps(result, indent=2))
