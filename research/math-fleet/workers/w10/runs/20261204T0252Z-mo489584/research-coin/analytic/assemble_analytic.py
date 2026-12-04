"""Rebuild the analytic checker translation unit from individually frozen components."""

from hashlib import sha256
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parent
FILES = [
    ("FiniteLaplace.lean", "32f92080e83b550d7ff846ed24c3c6d99ef6014cea01b5705c274a7559532d6c"),
    ("HistogramSuffix.lean", "fcce0581526583f9fd86fc67005506121fe3f33afaed2b6c1125fadc7f6476c1"),
    ("WordSandwichSuffix.lean", "54f606ee6f26d3deabe391e473d84216b87c0bda21e030e6905d841c1c311c22"),
    ("AbelLimitSuffix.lean", "1b78ec7c264058c2df3900bc0e41ff63e42f72f6e11e3e19d3dc76a40f6fabe3"),
    ("GeometricScale.lean", "471e85fa99bd2d6c48d78f37a249b22992d93e9eed50facfcdab22c6c5164f6d"),
    ("DenominationMomentSuffix.lean", "3ea0b12e0025d84f6781306e8864eb47c08f58f672f79a526bdee341fea91417"),
    ("MomentMinorant.lean", "b94a2392aa2d8cc570b2cc4bd87cafcc0b1b74cedc95bbb21ad5fadecba93767"),
    ("PolynomialMoments.lean", "ca8186a2aea1bed7077fb8eead985cd04ed915ed1910eb9f5fae4a51bb6044aa"),
]


def digest(data):
    return sha256(data).hexdigest()


def main():
    components = []
    fragments = []
    line_number = 1
    for index, (filename, expected) in enumerate(FILES):
        raw = (ROOT / filename).read_bytes()
        if digest(raw) != expected:
            raise ValueError(f"{filename} differs from its recorded SHA256")
        if not raw.endswith(b"\n"):
            raise ValueError(f"{filename} has no terminal line break")
        lines = raw.splitlines(keepends=True)
        omitted = [i for i, line in enumerate(lines, 1) if index and line == b"import Mathlib\n"]
        keep = [line for i, line in enumerate(lines, 1) if i not in omitted]
        fragment = b"".join(keep)
        components.append({
            "filename": filename,
            "source_sha256": expected,
            "omitted_source_lines": omitted,
            "fragment_sha256": digest(fragment),
            "aggregate_first_line": line_number,
            "aggregate_last_line": line_number + len(keep) - 1,
        })
        fragments.append(fragment)
        line_number += len(keep)
    aggregate = b"".join(fragments)
    reports = re.findall(rb"^#print axioms ([A-Za-z0-9_.]+)$", aggregate, re.MULTILINE)
    if len(reports) != 28 or len(set(reports)) != 28:
        raise ValueError("Expected 28 unique explicit axiom reports")
    report_names = [name.decode("ascii") for name in reports]
    manifest = {
        "artifact": "AnalyticCore.lean",
        "sha256": digest(aggregate),
        "bytes": len(aggregate),
        "line_count": aggregate.count(b"\n"),
        "assembly": "Concatenate in order without separators. Omit only exact subsequent import Mathlib lines.",
        "assembler": Path(__file__).name,
        "assembler_sha256": digest(Path(__file__).read_bytes()),
        "components": components,
        "expected_axiom_reports": report_names,
    }
    (ROOT / "AnalyticCore.lean").write_bytes(aggregate)
    (ROOT / "ANALYTIC_CORE_INPUT.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(manifest["sha256"])
    print("\n".join(report_names))


if __name__ == "__main__":
    main()
