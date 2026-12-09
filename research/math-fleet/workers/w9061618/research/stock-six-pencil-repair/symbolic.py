"""Check the geometric lemmas in the repaired six-line pencil directly against Mathlib."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

packet,formal,out=[Path(v).resolve() for v in sys.argv[1:]]
out.mkdir(parents=True,exist_ok=True)
manifest=json.loads((packet/"manifest.json").read_bytes())
raw=(packet/Path(manifest["path"]).name).read_bytes()
assert hashlib.sha256(raw).hexdigest()==manifest["sha256"]
_,separator,source=raw.decode("utf8").partition("\n")
assert separator and "theorem erased_pairwise" in source
prefix,separator,_=source.partition("namespace E19MaskTable")
assert separator and "theorem pencil_coordinates" in prefix
geo=out/"Geometric.lean"
geo.write_text("import Mathlib\n"+prefix+"\n#print axioms E19FullSupport.pencil_coordinates\n",encoding="utf8")
argv=["lake","env","lean",str(geo)]
(out/"geometry.command").write_text(subprocess.list2cmdline(argv)+"\n",encoding="utf8")
with (out/"geometry.stdout").open("wb") as so,(out/"geometry.stderr").open("wb") as se:
    rc=subprocess.run(argv,cwd=formal,stdout=so,stderr=se).returncode
(out/"geometry.exit").write_text(str(rc)+"\n",encoding="utf8")
print((out/"geometry.stdout").read_text(errors="replace")[-20000:])
print((out/"geometry.stderr").read_text(errors="replace")[-20000:])
sys.exit(rc)
