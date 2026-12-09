"""Audit either official kernel receipt format against the frozen maximum-six Lean archive."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from zipfile import ZipFile

ARCHIVE_SHA = "52171c9cec67be15d8e6f4b650c1f1ebfc6e29aef4d0a841e7bcacd0b3cdcba9"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
ANALYTIC = "e9ec53b7e7948f57eb577fd27abc9534ad9312e2"
EXTRA_SMALL_SHA = "772807260b02a2ff8bbbb0523de3aa345b586ec5db986a4892b8071099df9599"
GENERATED_SOURCES = {217: "54639af5597a8b7f2f056c45548d340a6e5785fe",
                     219: "01f3fbe2f457088de85cc9c4021ec898e7100be3"}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PRINT_RESPONSE = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", re.S)
PRINT_COMMAND = re.compile(r"^#print axioms\s+([\w.]+)\s*$", re.M)
DIAGNOSTIC = re.compile(r"(?mi)^.*\b(?:error|warning)(?:\(|:)")
POSITIVE = "A154258.MaximumCommonPrime.Positive."


def digest(data):
    return sha256(data).hexdigest()


def audit(args):
    metadata = json.loads(args.github.read_text())
    assert metadata["run"]["conclusion"] == metadata["job"]["conclusion"] == "success"
    assert digest(args.receipt_zip.read_bytes()) == metadata["artifact"]["digest"].removeprefix("sha256:")
    assert digest(args.archive.read_bytes()) == ARCHIVE_SHA
    declarations = {}
    modules = set()
    newline_changes = []
    occurrences = 0
    with ZipFile(args.archive) as sources, ZipFile(args.receipt_zip) as receipts:
        manifest = json.loads(sources.read("source-map.json"))
        assert len(manifest) == 218
        summaries = {p: json.loads(receipts.read(p)) for p in receipts.namelist()
                     if p.endswith("summary.json")}
        generated = [s for s in summaries.values() if "total_modules" in s]
        assert len(generated) <= 1 and summaries
        if generated:
            summary = generated[0]
            count = summary["total_modules"]
            assert summary["source"] == GENERATED_SOURCES[count]
            assert summary["analytic"] == ANALYTIC
            assert summary["small_modules"] == 137 and summary["global_modules"] == count - 137
        else:
            assert len(summaries) == 1
            summary = next(iter(summaries.values()))
            count = summary["modules"]
            assert count == 218 and summary["archive_sha256"] == ARCHIVE_SHA
        assert summary["exit"] == 0 and LEAN in summary["lean"] and "4.33.1," in summary["lean"]
        assert summary["formal_conjectures"] == FORMAL and summary["mathlib"] == MATHLIB
        expected = set(manifest)
        if generated:
            expected.add("SevenSmallComplete")
        if count == 217:
            expected -= {"OddInputSix", "MaximumOddInputProgression"}
        for path in receipts.namelist():
            if not path.endswith(".json") or path in summaries:
                continue
            receipt = json.loads(receipts.read(path))
            module = receipt["module"]
            assert module in expected and module not in modules and receipt["exit"] == 0, module
            modules.add(module)
            if module == "SevenSmallComplete":
                raw = args.supplemental_source.read_bytes()
                assert digest(raw) == EXTRA_SMALL_SHA
            else:
                raw = sources.read("lean/" + module + ".lean")
                assert digest(raw) == manifest[module]["sha256"]
            if digest(raw) != receipt["source_sha256"]:
                windows = raw.replace(b"\r\n", b"\n").replace(b"\n", b"\r\n")
                assert generated and digest(windows) == receipt["source_sha256"], module
                newline_changes.append(module)
            assert receipt.get("lean", receipt.get("version")) == summary["lean"], module
            assert receipt["command"][1:] == ["-j1", "-DwarningAsError=true", "-o", module + ".olean", module + ".lean"]
            stdout = receipt["stdout"]
            assert not DIAGNOSTIC.search(stdout), (module, stdout)
            printed = {name: [v.strip() for v in values.split(",") if v.strip()]
                       for name, values in PRINT_RESPONSE.findall(stdout)}
            if "axioms" in receipt:
                assert receipt["axioms"] == printed, module
            for declaration in PRINT_COMMAND.findall(raw.decode("utf-8")):
                hits = [name for name in printed if name == declaration or name.rsplit(".", 1)[-1] == declaration]
                assert len(hits) == 1, (module, declaration, hits)
            for name, axioms in printed.items():
                assert set(axioms) <= ALLOWED, (module, name, axioms)
                assert name not in declarations or set(declarations[name]) == set(axioms)
                declarations[name] = axioms
            occurrences += len(printed)
        assert modules == expected
    targets = [POSITIVE + n for n in ("no_seven", "no_seven_with_fixed_summand", "maximum_positive_length",
                                      "original_length_le_six", "maximum_original_length", "maximum_common_odd_prime_length")]
    if count in (218, 219):
        targets += [POSITIVE + "six_odd_inputs", POSITIVE + "maximum_odd_input_length"]
    targets += ["A154258.MaximumCommonPrime.six_genuine", "A154258.SevenGrid.P0.phase_excluded",
                "A154258.SevenGrid.P1.phase_excluded"]
    assert set(targets) <= declarations.keys(), set(targets) - declarations.keys()
    assert {f"SevenGridP{phase}B{block:02}" for phase in (0, 1) for block in range(30)} <= modules
    return {"github": metadata, "verified_summary": summary, "source_sha256": ARCHIVE_SHA,
            "source_digests_checked": count, "exact_source_digests": count - len(newline_changes),
            "windows_newline_equivalent_sources": sorted(newline_changes), "audited_print_occurrences": occurrences,
            "unique_audited_declarations": len(declarations),
            "union_of_axioms": sorted({a for axioms in declarations.values() for a in axioms}),
            "target_axioms": {target: declarations[target] for target in targets}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("--receipt-zip", "--github", "--archive", "--output"):
        parser.add_argument(option, type=Path, required=True)
    parser.add_argument("--supplemental-source", type=Path, default=Path(__file__).with_name("SevenSmallComplete.lean"))
    args = parser.parse_args()
    report = audit(args)
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(report["source_digests_checked"], report["audited_print_occurrences"],
          report["unique_audited_declarations"], report["union_of_axioms"])
