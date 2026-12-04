"""Recompute a primary projection from the p-adic arithmetic on the even Mumford chart."""
import argparse,os,subprocess
from pathlib import Path
HERE=Path(__file__).resolve().parent
def run(gp,p,ell):
    start=f'pr={p};el={ell};\nread("../odd/arithmetic.gp");\nread("cells{p}.gp");\nread("projection.gp");\n'
    out=subprocess.run([gp,'-fq','-s','250M'],input=start,text=True,cwd=HERE,capture_output=True,check=True)
    if out.stderr:raise RuntimeError(out.stderr)
    return out.stdout
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('p',type=int);ap.add_argument('ell',type=int);ap.add_argument('--gp',default='gp')
    args=ap.parse_args()
    print(run(args.gp,args.p,args.ell),end='')
