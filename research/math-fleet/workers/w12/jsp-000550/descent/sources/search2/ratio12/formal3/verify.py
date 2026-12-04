"""Check all formal-group rows and their coupled reciprocal curve images at three."""
import argparse
import itertools
import json
import math
import subprocess
from pathlib import Path
from cells import get_cells

HERE=Path(__file__).resolve().parent


def index(coefficients,orders,relations):
    v=list(coefficients)
    for i in reversed(range(len(orders))):
        q,v[i]=divmod(v[i],orders[i])
        carry=relations[i]
        for j in range(i):
            carry,digit=divmod(carry,orders[j])
            v[j]+=q*digit
        assert carry==0
    out=0
    for i in reversed(range(len(orders))):out=out*orders[i]+v[i]
    return out


def main():
    ap=argparse.ArgumentParser();ap.add_argument("--gp",default="gp");gp=ap.parse_args().gp
    output={}
    for n in [2,3,4]:
        data=get_cells(n)
        expected=json.loads((HERE/f"cells{n}.gp").read_text().strip().removeprefix("inputF=").removesuffix(";"))
        assert expected==[list(row) for row in data]
        code=f'nF={n};\nread("../odd/arithmetic.gp");\nread("cells{n}.gp");\nread("formal.gp");\n'
        run=subprocess.run([gp,"-fq","-s","500M"],input=code,text=True,cwd=HERE,capture_output=True,check=True)
        assert not run.stderr and run.stdout==(HERE/f"n{n}.txt").read_text()
        lines=run.stdout.splitlines()
        level,relations,sz,columns=json.loads(lines[0][6:])
        assert n==level and math.prod(v[0] for v in relations)==sz
        ords,rels=zip(*relations)
        for i in range(6):
            assert index([int(i==j) for j in range(6)],ords,rels)==columns[i]
            assert index([(3**(n-1))*int(i==j) for j in range(6)],ords,rels)==0
        pts=[json.loads(line[5:]) for line in lines[1:]]
        assert [v[:2] for v in pts]==expected
        selected=sorted({v[2] for v in pts})
        assert min(selected)>=0 and max(selected)<sz
        assert sz==3**(2*(n-1)) and len(selected)==3**(n-1)
        output[n]={"global_coefficient_modulus":3**(n-1),"formal_depth_over_ramified_field":2*n-1,
                   "Mumford_key_modulus":3**n,"generated_formal_classes":sz,"polycyclic_orders":ords,
                   "polycyclic_relations":rels,"admitted_indices":selected}
    print(json.dumps(output,indent=2))


if __name__=="__main__":main()
