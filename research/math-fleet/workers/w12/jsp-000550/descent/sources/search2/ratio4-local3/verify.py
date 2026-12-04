"""Rebuild coefficient-four ternary specializations and test the boundary grid witness."""
import argparse
import itertools
import json
import subprocess
from pathlib import Path

HERE=Path(__file__).resolve().parent


def fake(v):
    out=0
    for m,z in zip(v,(12,110,104,99),strict=False):
        if m%2: out^=z
    return out


def norm(v):
    a,b,c=v
    return min((a%4,b%4,c%4),((a+2)%4,(b+2)%4,c%4))


def main():
    ap=argparse.ArgumentParser();ap.add_argument("--gp",default="gp");gp=ap.parse_args().gp
    m=243;ss={x*x%m for x in range(m)};cells=set()
    for t in range(m):
        if t%3:
            a,b,c=t**5-4,-5*(t**3-4),4*(t-4)
            cells|={(t%27,(2*a*w+b)%27) for w in ss if ((a*w+b)*w+c)%m==0}
    assert len(cells)==21
    assert json.loads((HERE/"cells.gp").read_text()[7:-2])==[list(c) for c in sorted(cells)]
    run=subprocess.run([gp,"-fq","-s","600M","arithmetic.gp","cells.gp","candidates.gp"],cwd=HERE,input="",
                       capture_output=True,text=True,check=True)
    assert not run.stderr and run.stdout==(HERE/"candidates.txt").read_text()
    rows=[json.loads(l[5:]) for l in run.stdout.splitlines() if l.startswith("CELL ")]
    assert [r[:2] for r in rows]==[list(c) for c in sorted(cells)]
    al={norm(im) for _,_,im in rows}
    tern=[v for v in itertools.product(range(4), repeat=5) if fake(v) in (13,99,104) and norm((v[0]+v[3],v[1]+3*v[3],v[2]+2*v[3])) in al]
    assert [list(c) for c in tern]==json.loads((HERE/"mod4.json").read_text())
    dy=(HERE.parents[1]/"c/ratio4/dyadic.txt").read_text()
    dyset={tuple(json.loads(l[9:])) for l in dy.splitlines() if l.startswith("SURVIVOR ")}
    joint=sorted(set(tern)&dyset)
    assert [list(c) for c in joint]==json.loads((HERE/"joint4.json").read_text())
    assert (0,0,0,1,0) in joint
    print(json.dumps({"cells":21,"ternary_mod4_images":len(al),"ternary_coefficients":len(tern),
                      "joint_dyadic_ternary":len(joint),"boundary_witness":[1,2]},indent=2))


if __name__=="__main__":main()
