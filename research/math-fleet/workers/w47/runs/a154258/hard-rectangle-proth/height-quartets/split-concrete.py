"""Partition large mechanically generated Lean row proofs without changing their conclusions."""
from pathlib import Path
import re
import sys

source = Path(sys.argv[1])
out = Path(sys.argv[2])
out.mkdir(parents=True, exist_ok=True)
name = source.stem
ns = "SunA154258.QuartetConcrete." + name
body = source.read_text()
header = body[:body.index("def n : Nat")]
split = body.index("private def row_")
first = body[:split]
end = body.index("theorem finite_cover")
rows = re.split(r"(?=^private def row_\d+ : )", body[split:end], flags=re.MULTILINE)
rows = [r for r in rows if r.strip()]
assert len(rows) == int(re.search(r"theorem finite_cover \(s t : Fin (\d+)\)", body).group(1))
(out/(name+"Data.lean")).write_text(first + "end " + ns + "\n")
def imports(deps):
    return re.sub(r"^public import .+$", "\n".join("public import "+d for d in deps), header, count=1, flags=re.MULTILINE)
parts = []
for i in range(0, len(rows), 8):
    part = name+"Rows"+str(i//8)
    parts.append(part)
    proofs = "".join(rows[i:i+8]).replace("private theorem verified_", "theorem verified_")
    (out/(part+".lean")).write_text(imports([name+"Data"]) + proofs + "end "+ns+"\n")
(out/(name+".lean")).write_text(imports(parts) + body[end:])
print("\n".join([name+"Data", *parts, name]))
