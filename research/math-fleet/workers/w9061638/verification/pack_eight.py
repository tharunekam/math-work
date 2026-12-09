"""Reproduce the single-file eight-point rarity proof from its stock-checked inputs."""
import argparse
import hashlib
import json
import re
from pathlib import Path

TARGET = "erdos-132.R1.H1.R2.H3.R1.H2.R1.H1"
REDUCTION = "R_erdos_132_R1_H1_R2_H3_R1_H2_R1"
SOURCE_COMMIT = "7b0a1f4f2ec0ffd04cf65e0cbe8461c311b33ecd"
OUTPUT_SHA256 = "2aeaf8b3d707b37d3cd68b1b1c5ca243be96fb317eac007aed4caf021f041478"
IMPORT = re.compile(r"^(?:public )?import (\S+)[ \t]*$", re.M)
DECL = re.compile(r"^(?:(?:private|noncomputable|protected) )*(?:theorem|lemma|def|abbrev|inductive|instance|structure)\b")
SET_OPTION = re.compile(r"^set_option (maxRecDepth|maxHeartbeats) (\d+)( in)?$")


def clean_historical_warnings(name, source, edits):
    """Apply recorded Lean diagnostics at their original, checksum-bound positions."""
    spec = edits.get(name)
    if spec is None:
        return source
    lines = source.split("\n")
    for number, replacement in spec["newlines"].items():
        lines[int(number) - 1] = replacement
    theorem_name = ""
    for idx, line in enumerate(lines):
        head = re.match(r"^(?:private )?theorem ([^ (:{]+)", line)
        if head:
            theorem_name = head[1]
        for binder in spec["binders"].get(theorem_name, []):
            lines[idx] = re.sub(r"\b" + re.escape(binder) + r"\b", "_" + binder, lines[idx])
    return "\n".join(lines)


def specialize(name, source):
    if name == "SevenMain":
        # Eight-point endpoint deletion only uses these three enumeration lemmas.
        boundary = "set_option maxHeartbeats 1400000 in\n/-- Complete seven-site composition."
        stop = source.index(boundary)
        namespace = source.index("namespace Erdos132.Seven")
        source = ("import PlanarGram\nimport FiveColors\nimport Mathlib.Data.Fin.Tuple.Basic\n\n"
                  + source[namespace:stop] + "end Erdos132.Seven\n")
    if name == "SevenAnchorTwelve":
        source = source.replace("import SevenMain\n", "import SevenMain\nimport AnchorRatios\n"
                                "import ScaledSquare\nimport ThreeReindex\nimport RhombusGeometry\n"
                                "import ScaledIrrational\n", 1)
    if name == "FiveColors":
        left = source.index("@[expose] def quadShape")
        right = source.index("end Erdos132.FiveColors", left)
        source = source[:left] + source[right:]
    if "(config := { decide := true })" in source:
        assert name in {"IrrationalChartTriples", "EquilateralMatching"}
        marker = "namespace Erdos132.Seven\n"
        assert source.count(marker) == 1
        facts = [
            f"@[local simp] private theorem {name}_label_{i}_ne_{j} : "
            f"({i} : Fin 4) ≠ {j} := by decide"
            for i in range(4) for j in range(4) if i != j
        ]
        source = source.replace(marker, marker + "\n" + "\n".join(facts) + "\n")
        source = source.replace(" (config := { decide := true })", "")
    return source


def single_file_body(name, source):
    # File-local attributes and options can be dropped or scoped once all bodies are in one module.
    options = {}
    body = []
    for line in source.splitlines():
        if line in {"module", "public section"} or IMPORT.fullmatch(line) or line.startswith("#print axioms "):
            continue
        match = SET_OPTION.fullmatch(line)
        if match and match[3] is None:
            options[match[1]] = match[2]
            continue
        line = line.replace("@[expose] ", "").replace("/--", "/-")
        if DECL.match(line):
            for key, value in options.items():
                body.append(f"set_option {key} {value} in")
        body.append(line)
    return f"-- {name}\nsection\n" + "\n".join(body).strip() + "\nend\n"


WRAPPER = """
/-- Every eight-point planar configuration with three or four distances has two rare distances. -/
theorem OMA.solution : OMA.R_erdos_132_R1_H1_R2_H3_R1_H2_R1.H1 := by
  intro A hcard _ _
  exact Erdos132.DiameterSeparation.two_rare_of_card_eight A hcard
"""


def pack(root, receipt, output):
    manifest = json.loads(receipt.read_bytes())
    assert manifest["source_commit"] == SOURCE_COMMIT
    assert manifest["closure_count"] == len(manifest["modules"]) == 75
    edits = json.loads(Path(__file__).with_name("historical-warning-edits.json").read_bytes())
    sources = {}
    for item in manifest["modules"]:
        data = (root / item["source"]).read_bytes()
        assert hashlib.sha256(data).hexdigest() == item["sha256"], item["source"]
        sources[item["module"]] = data.decode("utf-8")
    visited, imports, bodies = set(), set(), []

    def add(name):
        if name in visited:
            return
        visited.add(name)
        source = specialize(name, clean_historical_warnings(name, sources[name], edits))
        for dep in IMPORT.findall(source):
            if dep in sources:
                add(dep)
            elif dep.startswith("Mathlib."):
                imports.add(dep)
            elif dep not in {"Init", "OMAStatements.S_erdos_132"}:
                raise ValueError(f"Unknown import {dep} from {name}")
        bodies.append(single_file_body(name, source))

    add("EightMain")
    assert len(visited) == 65
    header = [f"import OMAReductions.{REDUCTION}"] + ["import " + dep for dep in sorted(imports)]
    content = "\n".join(header) + "\n\n-- Credit: @tharunekam\n" + "\n".join(bodies) + WRAPPER
    data = content.encode("utf-8")
    assert len(data) == 440653 and hashlib.sha256(data).hexdigest() == OUTPUT_SHA256
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_bytes(data)
    print(f"{len(visited)} source modules, {len(data)} bytes, SHA-256 {OUTPUT_SHA256}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--receipt", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    arguments = parser.parse_args()
    pack(arguments.source, arguments.receipt, arguments.output)
