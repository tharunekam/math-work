"""Preserve checked declarations while putting one profile's DAG in a single module."""
from pathlib import Path
import hashlib
import json
import re
import sys

D = Path(__file__).resolve().parent
plan = json.loads((D / sys.argv[1]).read_bytes())
adapter = sys.argv[2]
target = sys.argv[3]
names = plan["modules"] + [adapter]
assert len(set(names)) == len(names)
local_names = set(names)
imports = set()
bodies = []
bindings = {}
seen = set()
for name in names:
    source = (D / (name + ".lean")).read_bytes()
    text = source.decode()
    dependencies = []
    for line in re.findall(r"^import\s+([^\n]+)", text, re.MULTILINE):
        dependencies.extend(line.split())
    assert all(dep in seen for dep in dependencies if dep in local_names), name
    imports.update(dep for dep in dependencies if dep not in local_names)
    body = re.sub(r"^(?:prelude[ \t]*|import[^\n]*)\n", "", text, flags=re.MULTILINE)
    bodies.append(body.strip() + "\n")
    bindings[name] = hashlib.sha256(source).hexdigest()
    seen.add(name)
output = "prelude\n" + "".join("import " + name + "\n" for name in sorted(imports))
output += "\n" + "\n".join(bodies)
destination = D / (target + ".lean")
destination.write_text(output)
manifest = {
    "source_modules": bindings,
    "external_imports": sorted(imports),
    "output_module": target,
    "output_sha256": hashlib.sha256(destination.read_bytes()).hexdigest(),
    "transformation": "Topological concatenation of unchanged declaration bodies, dropping only prelude and import lines.",
}
(D / (target + ".source-map.json")).write_text(json.dumps(manifest, indent=2) + "\n")
print(target, len(names), len(output.encode()), manifest["output_sha256"])
