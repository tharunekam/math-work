"""Reconstruct a nonmatching 2-cover and verify its elliptic map and marked cubic invariant."""
import argparse
import ast
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

here = Path(__file__).resolve().parent
base = here.parent
previous = base / "matching-pairing" / "verified"
parser = argparse.ArgumentParser()
parser.add_argument("--gp", required=True)
parser.add_argument("--point", type=int, choices=[1, 2, 3], default=1)
args = parser.parse_args()
record = json.loads((here / f"point{args.point}.json").read_text())
image = json.loads((here / "compact.json").read_text())["image_M45"]
m = record["matching_mask"]
assert m == (13860996 ^ [0, 8404992, 2277420][args.point - 1])
sden, scoeff = record["matching_square_divisor"]
inputs = [base / n for n in ("classes.gp", "pair.gp", "shared45.gp", "outer_fields.gp", "matching-descent/global.gp")]
inputs += [previous / "setup.gp", previous / "fisher.gp"]
with tempfile.TemporaryDirectory() as tmp:
    driver = Path(tmp) / "compute.gp"
    lines = [
        f"currentMask={m};pointMatrix={record['ternary_point']};",
        f"ex=rel7(nfbasistoalg(nfinit(p45),Col({image})));",
        f"sj=nfbasistoalg(Jn,Col({scoeff})/{sden});",
        'if(!nfeltissquare(pairnf,norm(ex)),error("relative transfer norm"));',
        'newData(m)={my(j=mask7(m)/sj^2,u=ex*subst(lift(j),x,kred),d=u/norm(u));'
        'my(A=matrix(3,3,i,k,lin7(d*rr7^(i+k-2))),B=matrix(3,3,i,k,-polcoef(lift(d*rr7^(i+k-2)),1)/c17));'
        'if(!matdet(A)||norm(d)*norm(u)^2!=1,error("ternary data"));return([A,B,d,u]);}',
        'rawData(m)=newData(m);',
        f'read("{previous}/verify.gp");',
        'F=fisherData(currentMask,pointMatrix);M=newData(currentMask);',
        'if(F[2]!=M[3]*F[4]^2||!F[2],error("marked cubic class"));',
        'print("MARKED ",[poldegree(F[1],F[8]),F[6]!=0,F[7]!=0]);',
    ]
    driver.write_text("\n".join(lines) + "\n")
    result = subprocess.run([args.gp, "-q", "-s", "900M", *inputs, driver],
                            capture_output=True, text=True, check=True)
if result.stderr:
    raise RuntimeError(result.stderr)
cover, = [line for line in result.stdout.splitlines() if line.startswith("COVER ")]
assert "MARKED [4, 1, 1]" in result.stdout.splitlines()
mask, deg, coeffs, inv_i, inv_j = ast.literal_eval(cover.removeprefix("COVER "))
assert mask == m and deg == 4 and len(coeffs) == 5
digest = hashlib.sha256(json.dumps(coeffs, separators=(",", ":")).encode()).hexdigest()
print(json.dumps(dict(point=args.point, matching_mask=m, projected_unit_mask=512171,
    quartic_degree=4, normalized_coefficients_sha256=digest, invariant_I=inv_i,
    invariant_J=inv_j, elliptic_map_identity=True, exact_cubic_square_multiplier=True), indent=2))
