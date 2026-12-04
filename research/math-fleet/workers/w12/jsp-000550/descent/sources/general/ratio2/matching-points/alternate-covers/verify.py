"""Verify the degree-two functions and positive norm witnesses for three matching covers."""
import argparse
import ast
import json
import subprocess
import tempfile
from pathlib import Path

p=argparse.ArgumentParser()
p.add_argument("--gp",required=True)
args=p.parse_args()
here=Path(__file__).resolve().parent
base=here.parent.parent
models=json.loads((here/"models.json").read_text())
old=json.loads((here.parent/"integral_quartics.json").read_text())
H=[]
for line in (base/"field36-work"/"halves.txt").read_text().splitlines():
    if line.startswith("COORD [2,"):
        _,_,x,y=ast.literal_eval(line.removeprefix("COORD "))
        H.append([x,y])
assert len(H)==5 and len(models)==len(old)==3
commands=[]
for a,b in zip(models,old):
    assert a["mask"]==b["mask"]
    values=[a["mask"],a["generator_subset"],b["integral_coefficients_power_basis"],
            b["ordinate_multiplier_power_basis"],H,a["plane_norm_point"],
            a["parameter_change_row_major"],a["ordinate_scaling"],a["integral_quartic"]]
    commands.append("verifyCover("+",".join(str(v) for v in values)+");")
with tempfile.TemporaryDirectory() as tmp:
    driver=Path(tmp)/"data.gp"
    driver.write_text("\n".join(commands)+"\n")
    cp=subprocess.run([args.gp,"-q","-s","900M",base/"classes.gp",base/"pair.gp",
                       here/"verify.gp",driver],check=True,capture_output=True,text=True)
if cp.stderr:
    raise RuntimeError(cp.stderr)
observed=[ast.literal_eval(s.removeprefix("CHECKED ")) for s in cp.stdout.splitlines()
          if s.startswith("CHECKED ")]
expected=[[a["mask"],a["generator_subset"],max(abs(v) for denominator,nums in a["integral_quartic"]
                                             for v in nums if denominator==1)]for a in models]
assert observed==expected
print(json.dumps({"mask_generator_subset_and_integral_height":observed,
                  "generic_forward_and_inverse_verified":True,"plane_norm_witnesses":len(observed)},indent=2))
