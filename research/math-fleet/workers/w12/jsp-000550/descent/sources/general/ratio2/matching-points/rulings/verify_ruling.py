"""Verify every pencil identity and the chosen exact equivalence of ternary forms."""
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
base = here.parent.parent
quartics = json.loads((here.parent / "integral_quartics.json").read_text())
model = json.loads((here / "ruling_8404992.json").read_text())
points = []
for line in (base / "field36-work" / "halves.txt").read_text().splitlines():
    if line.startswith("COORD [2,"):
        _, _, x, y = ast.literal_eval(line.removeprefix("COORD "))
        points.append([x,y])
assert len(points) == 5 and model["point"] == "H2"
commands = [
    "fromPower(v)=Mod(Polrev(v[2],y),pairpoly)/v[1];",
    "fromBasis(v)=nfbasistoalg(pairnf,Col(v[2]))/v[1];",
    f"H=apply(p->apply(fromPower,p),{points});E0=qtwo[2][5];",
    'if(!vecprod(vector(5,j,ellisoncurve(E0,H[j]))),error("incorrect known point"));',
    '''pencil(g,s,Q)={my(a=g[5],b=g[4],c=g[3],d=g[2],e=g[1],
 xi=s^2*(Q[1]+E0.a2/3)-c/3,eta=s^3*Q[2],lam=-xi,beta=xi^2-4*a*e,
 A=[-a,-b/2,-lam/2,0;-b/2,-c+lam,-d/2,0;-lam/2,-d/2,-e,0;0,0,0,1],
 C=ellinit([0,c,0,b*d-4*a*e,a*d^2+b^2*e-4*a*c*e],pairnf));
 if(!ellisoncurve(C,[xi,eta])||!eta||!beta||4*matdet(A)!=eta^2,error("singular or incorrect pencil"));
 if((2*a*d+b*xi)^2-4*a*eta^2!=(b^2-4*a*(xi+c))*beta,error("norm identity"));
 my(U='U,V='V,Z='Z,pt=[(U-lam*Z)/(2*a),0,Z,V/2]~);
 if(-4*a*(pt~*A*pt)!=U^2-a*V^2-beta*Z^2,error("incorrect plane conic"));
 return([a,beta]);}''',
]
for packet in quartics:
    mask=packet["mask"]
    commands += [
        f"G=apply(fromPower,{packet['integral_coefficients_power_basis']});",
        f"s=fromPower({packet['ordinate_multiplier_power_basis']})/3;",
        f'for(k=1,31,my(P=[0]);for(j=1,5,if(bittest(k,j-1),P=elladd(E0,P,H[j])));pencil(G,s,P));print("VERIFIED ",[{mask},31]);',
    ]
    if mask == model["mask"]:
        commands += [
            "z=pencil(G,s,H[2]);",
            f"A=fromBasis({model['reduced_radicand']});B=fromBasis({model['reduced_target']});",
            f"t=apply(fromBasis,{model['form_change_row_major']});T=matrix(3,3,i,j,t[3*(i-1)+j]);",
            'K0=matdiagonal([1,-z[1],-z[2]]);K1=matdiagonal([1,-A,-B]);',
            'D=T~*K0*T;if(!matdet(T)||!D[1,1]||D!=D[1,1]*K1,error("incorrect ternary transformation"));',
            'if(T^-1*T!=matid(3),error("noninvertibility"));',
            'n=[nfeltnorm(pairnf,A),nfeltnorm(pairnf,B)];',
            'f=factor(idealnorm(pairnf,rnfdisc(pairnf,x^2-A)[1]));',
            'if(n!=[-5118,611302]||f!=[2,31;3,1;853,1],error("norm or relative discriminant"));',
            'print("REDUCED ",n);'
        ]
with tempfile.TemporaryDirectory() as tmp:
    gpfile = Path(tmp) / "ruling.gp"
    gpfile.write_text("\n".join(commands)+"\n")
    run = subprocess.run([args.gp,"-q","-s","400M",base/"classes.gp",base/"pair.gp",gpfile],
                         capture_output=True,check=True,text=True)
if run.stderr:
    raise RuntimeError(run.stderr)
verified = [ast.literal_eval(s.removeprefix("VERIFIED ")) for s in run.stdout.splitlines()
            if s.startswith("VERIFIED ")]
reduced = [ast.literal_eval(s.removeprefix("REDUCED ")) for s in run.stdout.splitlines()
           if s.startswith("REDUCED ")]
assert verified==[[p["mask"],31] for p in quartics] and reduced==[[-5118,611302]]
print(json.dumps({"pencil_identities_by_cover":verified,"reduced_field_norms":reduced[0],
                  "relative_discriminant_norm_factorization":[[2,31],[3,1],[853,1]],
                  "invertible_form_change":True},indent=2))
