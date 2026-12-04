"""Verify the compact Weierstrass model and the exact three rediscovered relations."""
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
data = json.loads((here / "search_curve.json").read_text())
old = []
for line in (base / "field36-work" / "halves.txt").read_text().splitlines():
    if line.startswith("COORD [2,"):
        _, _, x, y = ast.literal_eval(line.removeprefix("COORD "))
        old.append([x, y])
line, = [line for line in (base / "true-local" / "controls.txt").read_text().splitlines()
         if line.startswith("CONTROLS OR ANCHOR ")]
labels = ast.literal_eval(line.removeprefix("CONTROLS OR ANCHOR "))[3:]
labels[2] ^= labels[0]
labels[3] ^= labels[0]
assert len(old) == len(labels) == 5
commands = [
    "zkval(v)=nfbasistoalg(pairnf,Col(v[2]))/v[1];",
    "powval(v)=Mod(Polrev(v[2],y),pairpoly)/v[1];",
    f"u=apply(zkval,{data['curve_change']});",
    "baseE=qtwo[2][5];se=ellchangecurve(baseE,u);",
    f"if(se[1..5]!=apply(zkval,{data['weierstrass']}),error(\"model change\"));",
    f"controls={old};",
    "H=vector(5,i,ellchangepoint(apply(powval,controls[i]),u));",
    'if(!vecprod(vector(5,i,ellisoncurve(se,H[i]))),error("control point"));',
]
out = []
for point in data["rediscovered_points"]:
    coeffs = point["combination_with_this_abscissa"]
    mask = 0
    for coefficient, label in zip(coeffs, labels):
        if coefficient % 2:
            mask ^= label
    assert mask == point["matching_mask"]
    commands.extend([
        f"xwant=zkval({point['x']});c={coeffs};P=[0];",
        "for(i=1,5,P=elladd(se,P,ellmul(se,H[i],c[i])));",
        'if(#P!=2||P[1]!=xwant||!ellisoncurve(se,P),error("point relation"));',
        'if(!ellisoncurve(baseE,ellchangepointinv(P,u)),error("original abscissa map"));',
    ])
    out.append(mask)
commands.append('print("SEARCH CURVE VERIFIED");')
with tempfile.TemporaryDirectory() as temp:
    driver = Path(temp) / "check.gp"
    driver.write_text("\n".join(commands) + "\n")
    run = subprocess.run([args.gp, "-q", "-s", "750M", base / "classes.gp",
                          base / "pair.gp", driver], check=True, capture_output=True, text=True)
if run.stderr or "SEARCH CURVE VERIFIED" not in run.stdout.splitlines():
    raise RuntimeError(run.stderr or run.stdout)
print(json.dumps({"verified_weierstrass_coefficients": 5, "verified_control_relations": len(out),
                  "matching_masks": out}, indent=2))
