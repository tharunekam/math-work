#!/usr/bin/env python3
"""Fixed-budget strict, explicit-type, axiom and native gate for Adapter only."""
import datetime
import json
import re

import bounded as b

NAMES = ["fractionDecidableEq", "stateDecidableEq", "cursorDecidableEq", "cachedAdvance",
         "cachedAdvance_eq", "checkSegment", "checkSegment_sound", "checkSegment_preserves_residual"]
VERSION = "Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)"


def need(test, message):
    if not test:
        raise RuntimeError(message)


def main():
    original = b.HERE.parent / "h3-residual"
    pins = {
        original / "deps/PureNumericDefault.lean": "a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c",
        original / "deps/PureNumericDefault.olean": "17d6165e17493bfb30a5eff642ed152c886213d6f3b9c8b9f805c6779833f9b9",
        b.ROOT / "lemmas/H3ResidualF2f3/Composition.lean": "ce3b02f31ab334518261f09366ea86b3ce5b3bce84240d26e186d4603868739b",
        b.ROOT / "lemmas/H3ResidualF2f3/Composition.olean": "04d553a7f732b0d85696d6f7f7082b6d95dba6d1014188b75a96109f12169cce",
        original / "receipt.json": "bc28aba4032a830ab1e5e266e3241904d27d3929c915f495b520b5ddf94f83e8",
    }
    for path, expected in pins.items():
        need(b.sha(path) == expected, "frozen dependency: " + str(path))
    toolchain = json.loads((original / "inherited-evidence/toolchain.json").read_text())
    need(toolchain["verified_archive_sha256"] == "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235", "release archive")
    for name, expected in toolchain["binary_sha256"].items():
        need(b.sha(b.BIN / name) == expected, "authenticated executable: " + name)
    sources = [b.SOURCES / "Adapter.lean", b.HERE / "AdapterContracts.lean", b.HERE / "AdapterAxioms.lean"]
    before = {str(p.relative_to(b.ROOT)): b.sha(p) for p in sources}
    receipt = {"status": "RUNNING", "session_id": b.POLICY["session_id"], "claim_commit": b.POLICY["claim_commit"],
               "scope": "generic cached adapter and constructive exact cursor equality only",
               "source_sha256": before, "policy": b.POLICY, "commands": [],
               "driver_sha256": b.sha(__file__), "runner_sha256": b.sha(b.__file__),
               "dependency_sha256": {str(p.relative_to(b.ROOT)): h for p, h in pins.items()},
               "started_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
               "literal_rows_evaluated": [], "stock_verdict": None, "whole_H3_proved": False}
    out = b.HERE / "adapter-receipt.json"
    need(not out.exists(), "preserve earlier adapter receipt")

    def command(label, argv, cwd=b.ROOT, empty=False, marker=None):
        r = b.run(label, argv, cwd)
        receipt["commands"].append(r)
        b.save(out, receipt)
        need(r["exit_code"] == 0 and not any(r[k] for k in ("timed_out", "memory_limit_hit", "disk_limit_hit")), "bounded command: " + label)
        stdout, stderr = ((b.HERE / r[x]["path"]).read_text() for x in ("stdout", "stderr"))
        if empty:
            need(stdout == stderr == "", "strict clean streams: " + label)
        if marker is not None:
            need(stdout == marker and stderr == "", "exact native marker: " + label)
        return stdout

    try:
        b.save(out, receipt)
        v = command("adapter-version", ["lean", "--version"])
        need(v.strip() == VERSION, "Lean version")
        receipt["lean_version"] = v.strip()
        command("adapter-kernel-base", ["leanchecker", "-v", "PureNumericDefault"], marker="replaying PureNumericDefault\n")
        command("adapter-kernel-core", ["leanchecker", "-v", "lemmas.H3ResidualF2f3.Composition"], marker="replaying lemmas.H3ResidualF2f3.Composition\n")
        strict = ["lean", "-j1", "-M3500", "-DElab.async=false", "-DwarningAsError=true", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
        command("adapter-compile-final", strict + ["-o", "lemmas/H3SegmentedF2f3/Adapter.olean", "lemmas/H3SegmentedF2f3/Adapter.lean"], empty=True)
        command("adapter-contracts-compile", strict + ["-o", "AdapterContracts.olean", "AdapterContracts.lean"], cwd=b.HERE, empty=True)
        command("adapter-kernel", ["leanchecker", "-v", "lemmas.H3SegmentedF2f3.Adapter"], marker="replaying lemmas.H3SegmentedF2f3.Adapter\n")
        command("adapter-contracts-kernel", ["leanchecker", "-v", "AdapterContracts"], marker="replaying AdapterContracts\n")
        report = command("adapter-axioms", strict + ["AdapterAxioms.lean"], cwd=b.HERE)
        pattern = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
        found = {}
        for match in pattern.finditer(report):
            name, raw = match.groups()
            need(name not in found, "duplicate named axiom report")
            found[name] = [x.strip() for x in (raw or "").split(",") if x.strip()]
            need(set(found[name]) <= {"propext", "Classical.choice", "Quot.sound"}, "forbidden axiom")
        need(set(found) == {"H3SegmentedF2f3." + n for n in NAMES} and not pattern.sub("", report).strip(), "complete named axiom inventory")
        need(all(found["H3SegmentedF2f3." + n] == [] for n in NAMES[:3]), "constructive equality requires no axioms")
        need(before == {str(p.relative_to(b.ROOT)): b.sha(p) for p in sources}, "stable owned source bytes")
        need(all(b.sha(p) == h for p, h in pins.items()), "frozen dependencies unchanged")
        receipt["axioms"] = found
        receipt["objects"] = {str(p.relative_to(b.ROOT)): {"bytes": p.stat().st_size, "sha256": b.sha(p)}
                              for p in (b.SOURCES / "Adapter.olean", b.HERE / "AdapterContracts.olean")}
        receipt["status"] = "VERIFIED_GENERIC_CACHED_SEGMENT_ADAPTER"
    except Exception as error:
        receipt["status"] = "FAILED"
        receipt["failure"] = repr(error)
        print(repr(error), flush=True)
    finally:
        receipt["finished_utc"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
        receipt["experiment_sha256"] = b.sha(b.HERE / "experiment.json")
        receipt["owned_bytes_at_finish"] = b.owned_bytes()
        b.save(out, receipt)
    return 0 if receipt["status"] == "VERIFIED_GENERIC_CACHED_SEGMENT_ADAPTER" else 1


if __name__ == "__main__":
    raise SystemExit(main())
