"""Stage SHA-matched research modules and their canonical reduction imports."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

packet, canonical, formal, output = [Path(p).resolve() for p in sys.argv[1:]]
request = json.loads((packet / "forest/research-suite.json").read_bytes())
def git(*args):
    return subprocess.check_output(["git", "-C", str(canonical), *args], text=True).strip()
if git("rev-parse", "HEAD") != request["canonical_base"]:
    raise ValueError("Wrong canonical base")
if git("rev-parse", "HEAD:tools/oma_stage.lean") != request["stage_blob"]:
    raise ValueError("Wrong canonical module staging tool")
if json.loads((canonical/"data/catalog.json").read_bytes())["meta"]["upstreamCommit"] != subprocess.check_output(
        ["git","-C",str(formal),"rev-parse","HEAD"],text=True).strip():
    raise ValueError("Formal Conjectures differs from the canonical catalog")
output.mkdir()
decls = {}
externals = set()
for item in request["modules"]:
    source = packet / item["file"]
    raw = source.read_bytes()
    if source.resolve().parent not in [packet/"forest",packet/"forest-bridge",packet/"valuation53",packet/"general"] or source.name in decls:
        raise ValueError(f"Invalid or duplicate module {source}")
    if hashlib.sha256(raw).hexdigest() != item["sha256"]:
        raise ValueError(f"Source changed: {source.name}")
    names = item["theorems"]
    bridges = {
        "Unitary53Levels.lean": ["Repeated53Levels.unitary_twelve_levels"],
        "Unitary53Seed23.lean": ["Unitary53Level23.seed_prime", "Unitary53Level23.seed_dvd_of_level"],
    }
    if not names or (any(not t.startswith(source.stem + ".") for t in names)
                     and names != bridges.get(source.name)):
        raise ValueError(f"Invalid declarations for {source.name}")
    decls[source.name] = item["theorems"]
    (output/source.name).write_bytes(raw)
    externals.update(re.findall(r"^import (OMAReductions\.R_[A-Za-z0-9_]+)$",raw.decode(),re.M))
(output/"helpers.json").write_text(json.dumps(decls,indent=2)+"\n")
options="leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }"
lakefile=formal/"lakefile.toml"
text=lakefile.read_text()
for lib in ["OMAStatements","OMAReductions"]:
    (formal/lib).mkdir(exist_ok=True)
    if 'name = "'+lib+'"' in text:
        raise ValueError("Canonical module library already configured in fresh formal checkout")
    text += f'\n[[lean_lib]]\nname = "{lib}"\nglobs = ["{lib}.+"]\n{options}\n'
lakefile.write_text(text)
for module in sorted(externals):
    subprocess.run(["lean","--run",str(canonical/"tools/oma_stage.lean"),str(canonical),module,"--git"],cwd=formal,check=True,timeout=240)
subprocess.run(["lake","build",*sorted(externals)],cwd=formal,check=True,timeout=1800)
