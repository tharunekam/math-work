"""Restore the checked nine/ten theorem and grade the eleven- and ten-site chart reductions."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

packet = Path(sys.argv[1]).resolve()
dest = Path(sys.argv[2]).resolve()
receipt = Path("../receipt").resolve()
sys.path[:0] = [str(packet/"certificates"), str(packet/"checks")]
from assemble_nine_ten import main as restore_nine_ten
from order_proof_modules import DIRECTORIES, order

original_lean_path = [str(Path(s).resolve()) for s in os.environ["LEAN_PATH"].split(os.pathsep) if s]
imports = restore_nine_ten(packet/"certificates/nine-ten-checked-release.json", dest, packet)
local = Path.cwd().resolve()
compiled = {f.stem for folder in [local, *imports] for f in folder.glob("*.olean")}
targets = ["TwelveSharpResidual", "TwelveWordCoverage"]
directories = (*DIRECTORIES, "certificates/five-colour/hereditary", "certificates/five-colour/labelled-embeddings")
todo = order(packet, targets, compiled, directories)
if not todo or todo[-1].stem != targets[-1]:
    raise ValueError("the twelve-point reduction must be checked from source")
for f in todo:
    shutil.copyfile(f, local/f.name)
env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(local), *map(str, imports), *original_lean_path]))
subprocess.run([sys.executable, str(packet/"checks/grade-eleven-fields.py"), *[f.stem for f in todo]],
               env=env, check=True)
for name in ["TwelveSharpResidual", "TenHereditaryCoverage", "TwelveTenTableCoverage", "TwelveTenWordCoverage", "TenStarGeometry", "TenSpokeMeasurement", "TenProfileSignature", "TenPhysicalProfile", "TenNontriangularDeck", "TenAxialWordForms", "TenAxialPhysical", "ElevenAxialWordForms", "ElevenAxialPhysical", "TwelveElevenFiveTypes", "TwelveWordCoverage"]:
    row = json.loads((receipt/(name+".json")).read_text())
    if not row["clean"] or row["exit_status"] or row["axiom_reports"] != {"TwelveSharpResidual":3, "TenHereditaryCoverage":2}.get(name, 1):
        raise ValueError("missing clean original declaration for "+name)
    shutil.copyfile(local/(name+".lean"), receipt/(name+".lean"))
print("The twelve-site conclusion was checked separately from ten-site 19-word coverage and eleven-site 31-word coverage.")
