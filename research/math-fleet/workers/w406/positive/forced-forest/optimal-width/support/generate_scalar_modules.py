"""Split the exact Lucas arithmetic into independently checkable Lean modules."""

import ast
import hashlib
import json
from pathlib import Path
import sys


data_path, scalar_generator, output = [Path(value).resolve() for value in sys.argv[1:]]
data = json.loads(data_path.read_bytes())
rows = data["certificates"]
assert rows[0] == [2, 1, []] and len(rows) == 1046

# Preserve the precise executable definition from the earlier scalar source.
tree = ast.parse(scalar_generator.read_text())
assignments = [node for node in tree.body if isinstance(node, ast.Assign)]
header = next(ast.literal_eval(node.value) for node in assignments
              if any(isinstance(target, ast.Name) and target.id == "start"
                     for target in node.targets))
header = header.replace("import Init", "module\npublic import Init\n@[expose] public section", 1)
prefix = "MathFleet.W406.LucasArithmetic"
base = output / "MathFleet" / "W406" / "LucasArithmetic"
base.mkdir(parents=True, exist_ok=True)
manifest = []


def save(name, source, imports, theorem=None):
    path = base / (name + ".lean")
    raw = source.encode()
    path.write_bytes(raw)
    manifest.append({"module": prefix + "." + name,
                     "path": path.relative_to(output).as_posix(),
                     "sha256": hashlib.sha256(raw).hexdigest(),
                     "bytes": len(raw), "imports": imports,
                     "theorem": theorem})


save("Core", header + "\nend MathFleet.W406.LucasScalars\n", [])
names = []
for index, start in enumerate(range(1, len(rows), 16)):
    group = rows[start:start + 16]
    name = "Batch" + str(index).zfill(3)
    literals = ",\n  ".join(
        f"⟨{n},{witness},[{','.join(map(str, factors))}]⟩"
        for n, witness, factors in group
    )
    source = (
        "module\npublic import " + prefix + ".Core\n@[expose] public section\n\n"
        "namespace MathFleet.W406.LucasScalars\n\n"
        "set_option maxRecDepth 65536\n"
        "set_option maxHeartbeats 15000000\n\n"
        f"def rows{index} : List Entry := [\n  {literals}]\n\n"
        f"theorem good{index} : rows{index}.all checks = true := by decide +kernel\n\n"
        f"#print axioms good{index}\n"
        "end MathFleet.W406.LucasScalars\n"
    )
    save(name, source, [prefix + ".Core"],
         "MathFleet.W406.LucasScalars.good" + str(index))
    names.append(name)


def balanced(first, last, leaf, join):
    if last == first + 1:
        return leaf(first)
    middle = (first + last) // 2
    return join(balanced(first, middle, leaf, join),
                balanced(middle, last, leaf, join))


goal = balanced(0, len(names), lambda i: f"rows{i}.all checks = true",
                lambda left, right: f"({left} ∧ {right})")
proof = balanced(0, len(names), lambda i: f"good{i}",
                 lambda left, right: f"⟨{left}, {right}⟩")
imports = [prefix + "." + name for name in names]
source = "module\n" + "\n".join("public import " + name for name in imports)
source += ("\npublic section\n\nnamespace MathFleet.W406.LucasScalars\n\n"
           f"theorem all_correct : {goal} :=\n  {proof}\n\n"
           "#print axioms all_correct\nend MathFleet.W406.LucasScalars\n")
save("All", source, imports, "MathFleet.W406.LucasScalars.all_correct")
record = {"source_sha256": hashlib.sha256(data_path.read_bytes()).hexdigest(),
          "scalar_generator_sha256": hashlib.sha256(scalar_generator.read_bytes()).hexdigest(),
          "source_entries": len(rows), "checked_entries": len(rows) - 1,
          "targets": len(data["targets"]), "batch_size": 16,
          "modules": manifest}
(output / "manifest.json").write_text(json.dumps(record, indent=2) + "\n")
print(json.dumps({key: value for key, value in record.items() if key != "modules"}))
print("Generated", len(manifest), "source modules")
