#!/usr/bin/env python3
"""Focused checks of packet identity and fail-closed helper audit parsing."""
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("w35_helper_under_test", ROOT / "helper_verify.py")
H = importlib.util.module_from_spec(spec)
spec.loader.exec_module(H)


def rejected(action):
    try:
        action()
    except ValueError:
        return
    raise AssertionError("invalid input was accepted")


def main():
    packet = H.V.read_json(ROOT / "helper_packet.json")
    helpers = H.validate_packet(packet)
    source_root = ROOT.parent / "w35-work"
    for item in helpers:
        raw = (source_root / Path(item["source"]).name).read_bytes()
        assert H.V.sha256(raw) == item["sha256"]
        assert H.inspect_helper(raw.decode(), item["q"]) == (item["required_module"], item["declarations"])
    item = helpers[0]
    source = (source_root / Path(item["source"]).name).read_text()
    compiled, audit = H.staged_helper(source, item)
    for record in audit:
        lines = compiled.splitlines()
        assert lines[record["marker_line"] - 1] == '#print "' + record["nonce"] + '"'
        assert lines[record["report_line"] - 1] == '#print axioms _root_.' + record["theorem"]
    filename = "OMAW35Helper_test.lean"
    messages = []
    for record in audit:
        for line, data in ((record["marker_line"], record["nonce"]),
                           (record["report_line"], "'" + record["theorem"] + "' depends on axioms: [propext, Classical.choice, Quot.sound]")):
            messages.append({"fileName": filename, "severity": "information", "data": data,
                             "pos": {"line": line, "column": 0}})
    with tempfile.TemporaryDirectory(prefix="helper-selfcheck-", dir=ROOT) as temp:
        path = Path(temp) / "messages.jsonl"

        def parse(rows):
            path.write_text("\n".join(json.dumps(row) for row in rows) + "\n")
            return H.parse_axioms(path, filename, audit)

        assert set(parse(messages)) == set(item["declarations"])
        for text in ("sorryAx", "Lean.ofReduceBool", "Untrusted.fake"):
            bad = json.loads(json.dumps(messages))
            bad[1]["data"] = "'" + audit[0]["theorem"] + "' depends on axioms: [" + text + "]"
            rejected(lambda: parse(bad))
        rejected(lambda: parse(messages[1:]))
        rejected(lambda: parse([messages[0]] + messages))
        bad = json.loads(json.dumps(messages))
        bad[1]["fileName"] = "forged-file.lean"
        rejected(lambda: parse(bad))
        bad = json.loads(json.dumps(messages))
        bad[1]["pos"]["column"] = 1
        rejected(lambda: parse(bad))
        bad = json.loads(json.dumps(messages))
        bad[1]["severity"] = "error"
        rejected(lambda: parse(bad))

        # Exercise the exact canonical library configuration without downloading
        # dependencies or invoking the full helper build.
        formal = Path(temp) / "formal"
        results = Path(temp) / "configuration-receipt"
        formal.mkdir()
        results.mkdir()
        shutil.copyfile(ROOT.parent / "runtime/formal-conjectures/lakefile.toml", formal / "lakefile.toml")
        env = dict(os.environ, OMA_CHECK_GIT_SOURCE="1")
        H.original_library_configuration(ROOT.parent / "runtime/checker", formal, results, env)
        configuration = tomllib.loads((formal / "lakefile.toml").read_text())
        for name in ("OMAStatements", "OMAReductions"):
            libraries = [lib for lib in configuration["lean_lib"] if lib["name"] == name]
            assert len(libraries) == 1
            assert libraries[0]["globs"] == [name + ".+"]
            assert libraries[0]["leanOptions"] == {"autoImplicit": True, "relaxedAutoImplicit": True}

    for token in ('"quoted code"', '«quoted_identifier»', 'run_meta', 'run_elab', 'axiom', 'native_decide',
                  'set_option debug.skipKernelTC true in', '  set_option debug.skipKernelTC true in'):
        rejected(lambda: H.inspect_helper(source + "\n" + token + "\n", item["q"]))
    bad_packet = json.loads(json.dumps(packet))
    bad_packet["target_complete"] = True
    rejected(lambda: H.validate_packet(bad_packet))
    bad_packet = json.loads(json.dumps(packet))
    bad_packet["official_checked"] = True
    rejected(lambda: H.validate_packet(bad_packet))
    print(json.dumps({"status": "passed", "scope": "packet and audit-parser checks only",
                      "helpers": len(helpers), "declared_theorems": sum(len(x["declarations"]) for x in helpers),
                      "official_checked": False, "target_complete": False}, sort_keys=True))


if __name__ == "__main__":
    main()
