"""Generate ordered numeric case data and independent ordinary-kernel checks."""

from pathlib import Path
import argparse
import hashlib
import json
import re
import zipfile


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("coverage_archive", type=Path)
parser.add_argument("output", type=Path)
args = parser.parse_args()
root = Path(__file__).resolve().parent
data = json.loads((root / "numeric.json").read_bytes())
archive = args.coverage_archive.read_bytes()
assert hashlib.sha256(archive).hexdigest() == "15e15370624fdc4752ffacdc55fb3aeac2d9790a22c5ee7eee709acd32a26c84"
with zipfile.ZipFile(args.coverage_archive) as original:
    coverage = original.read("Archive45Coverage.lean").decode()
words = list(map(int, re.search(r"def catalogue : List Nat := \[([0-9, ]+)\]", coverage)[1].split(",")))
assert len(words) == len(set(words)) == 2892
lookup = {word: (upper, code) for word, upper, code in data["rows"]}
assert all(lookup[word][0] == 17 and word < 2**45 for word in words)
args.output.mkdir(exist_ok=True, parents=True)
namespace = "Erdos142Interval90.PhysicalDecision.Numeric.Full"
text = ["import NumericPhysicalDecision", "", "namespace " + namespace,
        "set_option maxRecDepth 65536", "",
        "noncomputable def partitions : Array (List Nat) := #[",
        ",\n".join("  " + str(widths) for widths in data["partitions"]) + "]", "",
        "def leafBits : Nat := " + str(data["leaf_bits"]), "",
        "#print axioms partitions", "#print axioms leafBits", "end " + namespace, ""]
(args.output / "NumericPhysicalPartitions.lean").write_text("\n".join(text))
parts = [words[index:index + 48] for index in range(0, len(words), 48)]
data_files = []
for index, members in enumerate(parts):
    name = f"NumericPhysicalData{index:02}"
    text = ["import NumericPhysicalPartitions", "", "namespace " + namespace,
            "set_option maxRecDepth 65536", "",
            f"noncomputable def part{index:02} : List Entry := [",
            ",\n".join(f"  ⟨{word}, 17, {lookup[word][1]}⟩" for word in members) + "]", "",
            f"#print axioms part{index:02}", "end " + namespace, ""]
    source = "\n".join(text)
    (args.output / (name + ".lean")).write_text(source)
    data_files.append({"module": name, "cases": len(members), "bytes": len(source.encode()),
                       "sha256": hashlib.sha256(source.encode()).hexdigest()})


def append_tree(names):
    if len(names) == 1:
        return names[0]
    middle = len(names) // 2
    return "(" + append_tree(names[:middle]) + " ++ " + append_tree(names[middle:]) + ")"


text = ["import NumericPhysicalData" + f"{index:02}" for index in range(len(parts))]
text.extend(["", "namespace " + namespace, "",
             "noncomputable def rows : List Entry := " + append_tree([f"part{index:02}" for index in range(len(parts))]),
             "", "#print axioms rows", "end " + namespace, ""])
source = "\n".join(text)
(args.output / "NumericPhysicalData.lean").write_text(source)
modules = []
for index, members in enumerate(parts):
    module = f"NumericPhysicalPart{index:02}"
    source = f"""import NumericPhysicalData{index:02}

namespace {namespace}
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem checked{index:02} : part{index:02}.all (Entry.check partitions leafBits) = true := by
  decide +kernel

theorem headers{index:02} :
    part{index:02}.all (fun entry => decide (entry.upper = 17 ∧ entry.left < 2^45)) = true := by
  decide +kernel

#print axioms checked{index:02}
#print axioms headers{index:02}
end {namespace}
"""
    (args.output / (module + ".lean")).write_text(source)
    modules.append({"module": module, "cases": len(members),
                    "sha256": hashlib.sha256(source.encode()).hexdigest(),
                    "encoded_digits": sum(len(lookup[word][1]) - 2 for word in members)})

report = {"catalogue_cases": len(words), "parts": modules,
          "data_parts": data_files,
          "partitions_sha256": hashlib.sha256((args.output / "NumericPhysicalPartitions.lean").read_bytes()).hexdigest(),
          "data_sha256": hashlib.sha256((args.output / "NumericPhysicalData.lean").read_bytes()).hexdigest(),
          "data_bytes": (args.output / "NumericPhysicalData.lean").stat().st_size,
          "catalogue_order": "Identical to the original accepted Archive45Coverage catalogue.",
          "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
(root / "generated.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps({key: value for key, value in report.items() if key not in {"parts", "data_parts"}} |
                 {"parts": len(modules), "largest_part_digits": max(row["encoded_digits"] for row in modules)}), flush=True)
