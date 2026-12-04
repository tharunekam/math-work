"""Rebuild the three compact quartics from the certified conic points and GL2 maps."""
import argparse
import ast
import json
from pathlib import Path
import subprocess
import tempfile

parser = argparse.ArgumentParser()
parser.add_argument("--gp", required=True)
args = parser.parse_args()
here = Path(__file__).resolve().parent
base = here.parent
cert = base / "matching-pairing" / "verified"
local = cert.parent / "fisher-local"
models = json.loads((here / "small_quartics.json").read_text())
sources = [base / name for name in [
    "classes.gp", "pair.gp", "shared45.gp", "outer_fields.gp", "matching-descent/global.gp",
]]
sources.extend(cert / name for name in ["setup.gp", "fisher.gp"])
sources.extend([local / "charts.gp", local / "charts_verify.gp", here / "model_charts.gp"])
commands = [
    "bf=pairnf;",
    "chartM(B)=matrix(2,2,i,j,nfbasistoalg(bf,Col(B[2*(i-1)+j])));",
    "encodeC(c)={my(v=nfalgtobasis(bf,c),d=denominator(v));return([d,Vec(d*v)]);}",
]
for i, model in enumerate(models, 1):
    commands.extend([
        f'read("{cert}/point{model["mask"]}.gp");',
        f"U=chartM(chartBasis[{i}])*chartM(reducedCharts[{i}]);",
        "if(!matdet(U),error(\"singular chart\"));",
        "F=changeFisher(fisherData(currentMask,pointMatrix),U);",
        'print("COMPACT ",[currentMask,vector(5,k,encodeC(polcoef(F[1],k-1,F[8])))]);',
    ])
with tempfile.TemporaryDirectory() as tmp:
    driver = Path(tmp) / "compact.gp"
    driver.write_text("\n".join(commands) + "\n")
    run = subprocess.run([args.gp, "-q", "-s", "750M", *sources, driver],
                         capture_output=True, text=True, check=True)
if run.stderr:
    raise RuntimeError(run.stderr)
got = [ast.literal_eval(line.removeprefix("COMPACT "))
       for line in run.stdout.splitlines() if line.startswith("COMPACT ")]
assert got == [[m["mask"], m["coefficients"]] for m in models]
print(json.dumps({"verified_masks": [m["mask"] for m in models],
                  "nonzero_GL2_determinants": len(got), "quartic_coefficients": 5 * len(got)}, indent=2))
