"""Audit the original Windows preparation artifact separately from theorem verification."""
import hashlib
import json
import zipfile


def inspect_preparation(entry, zipped, folder, job):
    formal = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
    mathlib = "0df444a360eaa60ab8c11dca51a86af692955474"
    compiler_commit = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
    with zipfile.ZipFile(zipped) as original:
        names = original.namelist()
        assert original.testzip() is None and len(names) == len(set(names))
        assert original.read("evidence-commit.txt").decode().strip() == entry["source"]
        assert original.read("formal-commit.txt").decode().strip() == formal
        assert original.read("lean-archive.sha256").decode().strip() == "c39360867edfff6b090f20c16e18581c969ce839b71e813d76022ec04ec73e4d"
        assert compiler_commit in original.read("lean-version.txt").decode("utf-8-sig")
        manifest = original.read("lake-manifest.json")
        assert hashlib.sha256(manifest).hexdigest() == "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
        packages = {p["name"]: p["rev"] for p in json.loads(manifest)["packages"]}
        assert packages["mathlib"] == mathlib
        steps = {s["name"]:s["conclusion"] for s in job["steps"]}
        assert steps["Prepare pinned Mathlib and the canonical Rule 30 module"] == "failure"
        assert steps["Compile research helpers and audit their exported theorems"] == "skipped"
        assert "receipt.json" not in names
        outputs = {n: original.read(n).decode("utf-8", errors="replace")
                   for n in ["cache.stdout","cache.stderr","canonical.stdout","canonical.stderr"] if n in names}
        tsv = original.read("packages.tsv") if "packages.tsv" in names else b""
        actual = dict(line.split("\t") for line in tsv.decode().splitlines()) if tsv else {}
        checked = {"files_present":list(outputs),"packages_tsv_crlf":tsv.count(b"\r\n"),
                   "packages_list_matches_manifest":actual == packages,"packages_count":len(actual)}
        if actual == packages and tsv.endswith(b"\r\n"):
            checked["diagnosis"] = "The Bash read loop retained CR in the expected package revision. Every normalized TSV revision matches the pinned manifest."
        else:
            checked["diagnosis"] = "Preparation failed before a verified package list; original stdout/stderr preserved."
        members = {name:hashlib.sha256(original.read(name)).hexdigest() for name in names}
    (folder/"diagnostics.json").write_text(json.dumps({"preparation":checked,"original_outputs":outputs,"steps":steps},indent=2)+"\n")
    result = {**entry,"source_commit":entry["source"],"passed":False,"modules":{},"root_proved":False,
              "preparation":checked,"original_member_sha256":members}
    (folder/"immutable-provenance.json").write_text(json.dumps(result,indent=2)+"\n")
    print("ORIGINAL_NATIVE_PREPARATION",json.dumps(checked),flush=True)
    return result
