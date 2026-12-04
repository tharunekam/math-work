"""Verify the short degree-36 representative and its transfer to the cubic étale algebra."""
import argparse
import ast
import json
from pathlib import Path
import subprocess
import tempfile

here=Path(__file__).resolve().parent
base=here.parent
sd=base.parents[1]/"search2"/"ratio2-steinberg-arithmetic"
p=argparse.ArgumentParser()
p.add_argument("--gp",required=True)
args=p.parse_args()
data=json.loads((here/"compact.json").read_text())
extra=json.loads((sd/"selmer-local"/"twist7_extra.json").read_text())
pcs=[json.loads(l)[0] for l in (sd/"projected-units"/"principals.jsonl").read_text().splitlines()]
ints=extra["images_zero_based_indices"]
assert len(set(ints))==len(ints)==281
Finputs=[pcs[j] for j in ints]
commands=[
    "F=nf;Mnf=nfinit(p45);",
    f"v=Col({data['source_F36']});z=Col({data['square_root_of_product_times_source']});",
    f"a=apply(Col,{Finputs});q=Col(vector(36,j,j==1));",
    'for(i=1,#a,q=nfeltmul(F,q,a[i]));if(nfeltmul(F,z,z)!=nfeltmul(F,q,v),error("source squareclass"));',
    "u=varhigher(\"transferVar\",x);fac=nffactor(Mnf,subst(F.pol,x,u));",
    'ix=select(i->poldegree(fac[i,1],u)==16,[1..matsize(fac)[1]]);if(#ix!=1,error("degree sixteen factor"));',
    "w=norm(Mod(subst(lift(nfbasistoalg(F,v)),x,u),fac[ix[1],1]));",
    f"out=Col({data['image_M45']});",
    'if(nfalgtobasis(Mnf,w)!=out||nfeltnorm(Mnf,out)!=nfeltnorm(F,v)^20,error("relative product"));',
    'print("CHECKED ",[#a,vecmax(abs(v)),#Str(vecmax(abs(out))),nfeltnorm(F,v)]);',
]
with tempfile.TemporaryDirectory() as tmp:
    driver=Path(tmp)/"verify.gp"
    driver.write_text("\n".join(commands)+"\n")
    cp=subprocess.run([args.gp,"-q","-s","700M",base/"classes.gp",base/"pair.gp",
                       base/"shared45.gp",sd/"field.gp",driver],capture_output=True,text=True,check=True)
if cp.stderr:
    raise RuntimeError(cp.stderr)
line,=[l for l in cp.stdout.splitlines()if l.startswith("CHECKED ")]
n,sz,ds,norm=ast.literal_eval(line.removeprefix("CHECKED "))
assert n==281 and sz==211 and ds==43
print(json.dumps({"source_count":n,"max_source_coordinate":sz,"max_target_coordinate_decimal_digits":ds,
                  "degree_36_norm":norm,"square_identity":True,"relative_degree_16_norm_identity":True},indent=2))
