#!/usr/bin/env python3
"""Exercise the canonical lower-proof staging guards with controlled compiler responses."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import tempfile

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver", type=Path)
    parser.add_argument("canonical_source", type=Path, nargs="?")
    args = parser.parse_args()
    mod = runpy.run_path(str(args.driver))
    namespace = mod["build_canonical_lower"].__globals__
    raw = mod["fetch_canonical_lower"]()
    if args.canonical_source:
        assert raw == args.canonical_source.read_bytes()
    assert len(raw) == mod["LOWER_BYTES"]
    assert hashlib.sha256(raw).hexdigest() == mod["LOWER_SHA256"]
    cases = ["valid", "changed_bytes", "forbidden_axiom", "compile_error", "reserved_collision"]
    for case in cases:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            work, out = root / "work", root / "results"
            work.mkdir()
            out.mkdir()
            receipt = {"modules": []}
            calls = []
            namespace["fetch_canonical_lower"] = lambda: raw + (b"x" if case == "changed_bytes" else b"")
            def invoke(argv, formal, env, folder, label, timeout):
                calls.append((folder.name, label))
                if label == "compile":
                    if folder.name == "prerequisite-canonical-lower":
                        assert Path(argv[-1]).read_bytes() == raw
                        if case == "compile_error":
                            raise ValueError("fixture compile error")
                    Path(argv[argv.index("-o")+1]).write_bytes(b"fixture compiled object")
                    return ""
                audit_source = Path(argv[-1]).read_text()
                assert audit_source.splitlines()[-1].startswith("#print axioms ")
                name = audit_source.splitlines()[-1].split()[-1]
                if folder.name == "prerequisite-canonical-lower":
                    assert name == "OMA.solution"
                    assert audit_source.splitlines()[0] == "import W34CanonicalLower"
                    if "/-!" not in audit_source:
                        return (f"'{name}' depends on axioms: [propext]\n"
                                "warning: This file has no module docstring\n")
                ax = "sorryAx" if case == "forbidden_axiom" and name == "OMA.solution" else "propext"
                return f"'{name}' depends on axioms: [{ax}]\n"
            namespace["invoke"] = invoke
            compiled = work / "W34CanonicalLower.olean"
            if case == "reserved_collision":
                compiled.write_bytes(b"prior fixture")
            entry = mod["build_canonical_lower"](work, root, {}, out, receipt, {"W34VerifiedLowerBridge", "W34Independent"})
            assert entry["status"] == ("built" if case == "valid" else "failed")
            assert entry == json.loads((out / "prerequisite-canonical-lower/reference.json").read_text())
            assert not list((out / "prerequisite-canonical-lower").glob("W34CanonicalLower.lean"))
            if case == "valid":
                assert entry["axioms"] == {"OMA.solution": ["propext"]}
                assert compiled.is_file()
            elif case == "reserved_collision":
                assert compiled.read_bytes() == b"prior fixture" and not calls
            else:
                assert not compiled.exists()
            if case == "changed_bytes":
                assert not calls
            if case == "forbidden_axiom":
                assert "disallowed axioms" in entry["error"]
            blocked = {} if case == "valid" else {"W34VerifiedLowerBridge": entry["error"]}
            modules = []
            for name in ["W34VerifiedLowerBridge", "W34Independent"]:
                local = work / (name + ".lean")
                local.write_text("-- scheduler fixture\n")
                modules.append(({"module": name, "source": local.name, "sha256": "0"*64,
                                 "declarations": [name+".result"]}, local))
            mod["check_modules"](modules, work, root, {}, out, 2, receipt, blocked)
            assert receipt["modules"][0]["status"] == ("compiled_and_audited" if case == "valid" else "failed")
            assert receipt["modules"][1]["status"] == "compiled_and_audited"
            if case != "valid":
                assert ("module-0", "compile") not in calls
    print(json.dumps({"scope": "synthetic lower-staging guards", "source_bytes": len(raw),
                      "fixture_read_exact_local_worker_mirror": True,
                      "source_sha256": mod["LOWER_SHA256"], "cases": cases,
                      "independent_module_passed_in_all_cases": True}))

if __name__ == "__main__":
    main()
