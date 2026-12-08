"""Require a fresh import and the canonical axiom allowlist for every public bridge theorem."""
from pathlib import Path
import json
import re

root=Path("result")
log=(root/"audit.log").read_text()
compile_log=(root/"compile.log").read_text()
if any(term in log+compile_log for term in ("sorryAx","declaration uses 'sorry'","error:")):
    raise ValueError("incomplete or rejected theorem")
verdict={}
for name in ("full_of_collision","pal_eq","palette_card","avoid_of_marker","avoid_of_labels","avoid_of_shade"):
    full="Erickson.AffinePalette."+name
    hit=re.search(re.escape(full)+r"' depends on axioms:\s*\[([^\]]*)\]",log)
    if not hit: raise ValueError("missing dependencies for "+name)
    deps=[s.strip() for s in hit[1].split(",")]
    if not set(deps)<={"propext","Classical.choice","Quot.sound"}:
        raise ValueError(deps)
    verdict[full]=deps
(root/"accepted.json").write_text(json.dumps(verdict,indent=2)+"\n")
