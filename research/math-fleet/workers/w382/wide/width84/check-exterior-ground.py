"""Check geometric propagation and replay concrete 90-site cases with the previously audited 20-site table."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
worker = here.parents[1]
build = Path(sys.argv[1]).resolve()
prior = Path(sys.argv[2]).resolve()
sys.path.insert(0, str(worker / "extrema"))
from check import COMPILER, PIN, audit, kernel

compiler = subprocess.check_output(["lean", "+" + PIN, "--version"], text=True).strip()
assert COMPILER in compiler and (build / "MaskCapacity20Complete.olean").is_file()
base = prior / "extrema/Extrema.lean"
data = base.read_bytes()
assert hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == "a91c26ff6ca9e331a49b816bf8dda6ea87b0f67c"
sources = [base, worker / "census/sparse-midpoint/Sparse33Logic.lean",
           here / "BitPropagation.lean", here / "InteriorCapacity.lean", here / "ExteriorSearch.lean",
           here / "ExteriorGround.lean"]
for source in sources:
    shutil.copyfile(source, build / source.name)
    kernel(build, source.stem)
public = {"BitPropagation": ["obstruction_absent", "forbidden_absent", "propagate", "remove_unchosen"],
          "InteriorCapacity": ["of_checked", "count_clip", "projected", "block_upper", "two_blocks"],
          "ExteriorSearch": ["feasible", "reject_sound", "refute_masks"],
          "ExteriorGround": ["separate_witnesses", "positive_core3", "positive_core9"] +
                            ["excluded"+str(i) for i in range(len(json.loads((here / "ground-exterior.json").read_text())["rows"]))]}
declarations = [(module, "Erdos142Interval90."+module+"."+name) for module,names in public.items() for name in names]
axioms = audit(build, "AuditExteriorGround", declarations)
assert set(axioms) == {n for _,n in declarations}
records = {src.stem: {"source_sha256": hashlib.sha256(src.read_bytes()).hexdigest(),
                      "object_sha256": hashlib.sha256((build/(src.stem+".olean")).read_bytes()).hexdigest(),
                      "command": (build/(src.stem+".command")).read_text(),
                      "stdout": (build/(src.stem+".log")).read_text(), "exit_status": 0} for src in sources}
result = {"worker": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"],
          "compiler": compiler, "table_archive_id": 15983683182, "modules": records, "axioms": axioms,
          "ordinary_kernel_exit_status": 0}
(build/"exterior-ground-receipt.json").write_text(json.dumps(result, indent=2)+"\n")
print(json.dumps(result, sort_keys=True))
