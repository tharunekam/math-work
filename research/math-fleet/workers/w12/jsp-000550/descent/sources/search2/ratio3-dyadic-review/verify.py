"""Independently generate every 14-bit center disk and verify all 49,888 dyadic comparisons."""
import argparse
import json
import math
import subprocess
from pathlib import Path

HERE=Path(__file__).resolve().parent
PROD=HERE.parents[1]/"c/next-ratio/mw3-complete"


def disks():
    modulus=1<<14
    squares={s*s%modulus for s in range(modulus)}
    out=[]
    for t in range(1,modulus,2):
        a,b,c=(pow(t,5,modulus)-3)%modulus,(-5*(pow(t,3,modulus)-3))%modulus,4*(t-3)%modulus
        zs={(2*a*w+b)%modulus for w in squares if ((a*w+b)*w+c)%modulus==0}
        out.extend([t,z] for z in sorted(zs))
    return out


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--gp",default="gp")
    args=ap.parse_args()
    cells=disks()
    assert len(cells)==6236
    prod=json.loads((PROD/"centers14.gp").read_text().strip().removeprefix("cellNext=").removesuffix(";"))
    assert cells==prod
    code="cellsH="+str(cells)+";\n"+'read("interpolate.gp");\n'
    run=subprocess.run([args.gp,"-fq","-s","600M"],input=code,cwd=HERE,
                       capture_output=True,text=True,check=True)
    assert not run.stderr,run.stderr
    table,result=run.stdout.splitlines()
    assert table.startswith("TABLE ") and result.startswith("EXHAUST ")
    table=json.loads(table[6:]);out=json.loads(result[8:])
    receipt=(PROD/"exhaust.txt").read_text().splitlines()
    expected=json.loads(receipt[0][6:])
    assert table==expected[4] and len(table)==8
    assert out[0]==out[1][0]==len(cells) and out[1][1]==0
    assert json.loads(receipt[1][8:])==[len(cells),len(cells),8*len(cells),0]
    print(json.dumps({"precision_bits_initial":600,"all_projective_odd_directions":8192,
                      "signed_center_disks":len(cells),"all_global_coefficients_compared":8*len(cells),
                      "distinct_108J_keys_mod32":table,"nonintegral_translated_keys":out[1][2],
                      "survivors":out[1][1]},indent=2))


if __name__=="__main__":
    main()
