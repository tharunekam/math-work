"""Split a generated table into independently elaborated Lean modules."""
from pathlib import Path
import re
import sys
n = int(sys.argv[1])
root = Path(f"Data{n}.lean")
source = root.read_text()
defs = re.findall(r"^def (?:table|parents)\w* .*?(?=\n\ndef |\nend )", source, flags=re.S | re.M)
if not defs: raise ValueError("no generated definitions")
chunks = [d for d in defs if re.match(r"def (?:table|parents)Chunk",d)]
routers = [d for d in defs if d not in chunks]
groups = [chunks[i:i+6] for i in range(0,len(chunks),6)]
names=[]
ns=f"Corner{n}Kernel"
for i,group in enumerate(groups):
    name=f"Table{n}Part{i:03d}";names.append(name)
    Path(name+".lean").write_text("import ResolutionPages\n\nopen Erdos142Interval90.Resolution\nnamespace "+ns+"\n\n"+"\n\n".join(group)+"\n\nend "+ns+"\n")
root.write_text("".join("import "+name+"\n" for name in names)+"\nopen Erdos142Interval90.Resolution\nnamespace "+ns+"\n\n"+"\n\n".join(routers)+"\n\nend "+ns+"\n")
print("parts",len(names),"chunks",len(chunks),"routing functions",len(routers))
