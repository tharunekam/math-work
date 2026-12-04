"""Check all exact ordinate rescalings without using the discovery lattice."""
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
old = json.loads((here / "small_quartics.json").read_text())
new = json.loads((here / "integral_quartics.json").read_text())
assert len(old) == len(new) == 3
commands = [
    "fromZK(v)=nfbasistoalg(pairnf,Col(v[2]))/v[1];",
    "fromP(v)=Mod(Polrev(v[2],y),pairpoly)/v[1];",
]
for a,b in zip(old,new):
    assert a["mask"] == b["mask"]
    commands.extend([
        f"G=apply(fromZK,{a['coefficients']});",
        f"W=fromP({b['ordinate_multiplier_power_basis']});",
        f"B=apply(fromP,{b['integral_coefficients_power_basis']});",
        'if(!W || B!=W^2*G,error("incorrect ordinate scaling"));',
        'V=vector(5,j,nfalgtobasis(pairnf,B[j]));',
        'if(denominator(V)!=1,error("nonintegral coefficient"));',
        f'print("CERTIFIED ",[{a["mask"]},vecmax(vector(5,j,vecmax(abs(V[j]))))]);',
    ])
with tempfile.TemporaryDirectory() as tmp:
    driver = Path(tmp) / "integral.gp"
    driver.write_text("\n".join(commands) + "\n")
    run = subprocess.run([args.gp, "-q", "-s", "500M", base / "classes.gp",
                          base / "pair.gp", driver], check=True, capture_output=True, text=True)
if run.stderr:
    raise RuntimeError(run.stderr)
observed = [ast.literal_eval(line.removeprefix("CERTIFIED ")) for line in
            run.stdout.splitlines() if line.startswith("CERTIFIED ")]
assert observed == [[v["mask"],v["maximum_integral_basis_entry"]] for v in new]
print(json.dumps({"integral_models_and_verified_heights": observed}, indent=2))
