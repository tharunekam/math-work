"""Check the two reduced models from the three explicit alternate degree-two maps."""
import argparse
import ast
import json
from pathlib import Path
import subprocess
import sys
import tempfile

here=Path(__file__).resolve().parent
base=here.parent.parent
p=argparse.ArgumentParser()
p.add_argument("--gp",required=True)
args=p.parse_args()
models=json.loads((here/"models.json").read_text())
old={r["mask"]:r for r in json.loads((here.parent/"alternate-covers"/"models.json").read_text())}
commands=[
    "ze(v)=nfbasistoalg(pairnf,Col(v[2]))/v[1];",
    "pe(v)=Mod(Polrev(v[2],y),pairpoly)/v[1];",
    "hom(g,a,b)=sum(i=1,5,g[i]*a^(i-1)*b^(5-i));",
    "ctrl=72/7;cv=subst(Vpair,x,ctrl)/qtwo[2][2];",
    'if(!nfeltissquare(pairnf,cv),error("missing control on original twist 7"));',
    f"c=apply(pe,{models['control_at_original_t_8_over_7']});",
    'if(c[1]!=1||hom(c,x,1)!=subst(Vpair,x,x+ctrl)/subst(Vpair,x,ctrl),error("Magma control coefficients"));',
]
for model in models["targets"]:
    mask=model["mask"]
    source=old[mask]["integral_quartic"]
    commands.extend([
        f"g=apply(ze,{source});m=apply(ze,{model['matrix_row_major']});",
        f"s=ze({model['ordinate_scale']});v=apply(ze,{model['integral_basis_coefficients']});",
        f"w=apply(pe,{model['power_basis_coefficients']});",
        'if(!s||m[1]*m[4]==m[2]*m[3]||v!=w||hom(w,x,1)!=s^2*hom(g,m[1]*x+m[2],m[3]*x+m[4]),error("exact parameter or ordinate identity"));',
        'c=vector(5,i,nfalgtobasis(pairnf,v[i]));if(denominator(c)!=1,error("nonintegral coefficient"));',
        f'print("CHECKED ",[{mask},vecmax(vector(5,j,vecmax(abs(c[j]))))]);',
    ])
    native=subprocess.check_output([sys.executable,here/"make_magma.py",str(mask)])
    assert native==(here/f"direct_{mask}.m").read_bytes()
with tempfile.TemporaryDirectory() as tmp:
    path=Path(tmp)/"check.gp"
    path.write_text("\n".join(commands)+"\n")
    cp=subprocess.run([args.gp,"-q","-s","600M",base/"classes.gp",base/"pair.gp",path],
                       capture_output=True,check=True,text=True)
if cp.stderr:
    raise RuntimeError(cp.stderr)
rows=[ast.literal_eval(l.removeprefix("CHECKED ")) for l in cp.stdout.splitlines()
      if l.startswith("CHECKED ")]
assert rows==[[8404992,2362],[2277420,4008]]
print(json.dumps({"mask_and_maximum_integral_basis_entry":rows,"control_direction":"8/7",
                  "original_quartic_ordinate_square":True,"native_inputs_byte_exact":True},indent=2))
