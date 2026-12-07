"""Check the physical row guards, terminal routing, and the data-free width-23 bound."""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CURRENT = HERE.parents[2]
PORTABLE = CURRENT / "native/portable21"
ORIGIN, PRIOR, EXE, BUILD, OUT, SUPPORT = map(lambda arg: Path(arg).resolve(), sys.argv[1:7])
SUPPORT_SHA = "0d30a15ecb95423360fe8f007227c13343732fcf"
assert subprocess.check_output(["git", "-C", SUPPORT, "rev-parse", "HEAD"], text=True).strip() == SUPPORT_SHA
sys.path.insert(0, str(CURRENT / "native/forty-with-fourteen-even/seed7576119"))
from project import VERSION, prepare

stock, base, original_sha, commands = prepare(ORIGIN, PRIOR, EXE, BUILD, OUT, foundations=())
sources = {}
def build(path):
    target = BUILD / path.name
    shutil.copyfile(path, target)
    sources[path.stem] = sha256(target.read_bytes()).hexdigest()
    stock.kernel(BUILD, path.stem)

build(SUPPORT / "research/math-fleet/workers/w382/census/opposed20/difference-trace/independent/mixed-front/capacity23/Width23Core.lean")
for name in ("Positive22", "PositivePhysical", "WholeRight", "MixedFront", "PositiveRules", "FourHundredRows",
             "RowMixedFront", "NearSupersets", "TerminalFar", "TerminalRouting", "RowSearch23", "RowSearch23Ground"):
    matches = list(PORTABLE.rglob(name + ".lean"))
    if len(matches) != 1:
        raise ValueError((name, matches))
    build(matches[0])
tests = [("FourHundredRows", "FourTermInterval.PositiveRules.physicalTable_correct"),
         ("RowMixedFront", "Erdos142Interval90.MixedFront.row_excluded_sound"),
         ("NearSupersets", "Erdos142Interval90.NearSupersets.sound"),
         ("TerminalRouting", "Erdos142Interval90.TerminalRouting.left_sound"),
         ("TerminalRouting", "Erdos142Interval90.TerminalRouting.terminal_lookup_sound"),
         ("RowSearch23", "FourTermInterval.MaskCapacity.Width23.RowSearch.geometric_upper"),
         ("RowSearch23Ground", "FourTermInterval.MaskCapacity.Width23.RowSearch.ground")]
axioms = stock.audit(BUILD, "PhysicalRowSearchAudit", tests)
receipt = {"commit": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"], "compiler": VERSION,
           "support": SUPPORT_SHA, "provider": base["id"], "provider_sha256": original_sha,
           "input_sha256": sources, "commands": commands, "axioms": axioms, "exit_status": 0}
(OUT / "row-search.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
