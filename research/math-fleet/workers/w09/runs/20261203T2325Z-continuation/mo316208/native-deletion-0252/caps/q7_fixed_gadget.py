"""Exact unbounded-HH search for the two-edge single-pole Q7 upper gadget."""
import argparse
from collections import Counter,defaultdict
from fractions import Fraction
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

from residue_sat import build
from search import CADICAL
from verify_orbit import certify

PACKET=((10,-2),(-3,11),(-10,18),(25,-17),(7,5),(4,8),(3,9),(0,12))
PERIOD=[(25-a,25-b)for a,b in PACKET]

def profile(C,g):
    assert g in (4,28) and C>=max(25,13+g//2)
    H=C-13
    hh=(H+g//4,H-g//4)
    bridge=(H-g//2,-g//2)
    slots={(x,k) for e in PACKET for k in (0,1) for x in range(C-e[k]-8,-1,-8)}
    used={(hh[0],0),(hh[1],1),(bridge[0],0)}
    assert used<=slots
    req=slots-used
    assert sum(1-2*k for x,k in req)==sum(x*(1-2*k) for x,k in req)==0
    return hh,bridge,slots,req

def verify(C,g,es):
    hh,bridge,slots,req=profile(C,g); X=set(map(tuple,es))
    assert hh in X and bridge in X and all(min(e)>=0 for e in X-{bridge})
    occ=[(v,k)for e in X for k,v in enumerate(e)if v>=0]
    assert len(occ)==len(set(occ)) and set(occ)==slots
    assert all(a!=b and (b,a) not in X for a,b in X)
    residues=defaultdict(Fraction)
    for a,b in X:
        if (a,b)==bridge:
            l=-b;residues[2*(a+l)]+=Fraction(1,2*l);residues[2*(a-l)]-=Fraction(1,2*l)
        else:residues[a+b]+=Fraction(1,2*(b-a))
    s=C-13-g
    assert {k:v for k,v in residues.items() if v}=={2*s:Fraction(-1,g)}
    v=certify(C-25,8,bridge[0],X-{bridge},PERIOD,True,expected_prefix={sum(hh):Fraction(2,g)})
    orig=next((a,b)for a,b in PACKET if b-a==g)
    residue=(2*C-s-sum(orig))%16
    return dict(status=v['status'],C=C,gap=g,pole=s,actual_residue=str(Fraction(-1,g)),deleted_packet_edge=orig,n_mod16=residue,bridge=bridge,hh_fixed=hh,upper_trace=v)

def cyclecuts(C,es,g):
    hh,bridge,_,_=profile(C,g);N=dict(es);n=C+9+8*max(abs(a-b)for a,b in PACKET)+64
    for k in range((n-C+25)//8+2):
        for a,b in PACKET:N[C+8*k-a]=C+8*k-b
    seen=set();cycles=[]
    for x in N:
        p={};u=x
        while u in N and u not in seen and u not in p:p[u]=len(p);u=N[u]
        if u in p:cycles.append([(a,N[a]) for a,j in p.items() if j>=p[u] and (a,N[a])in es and (a,N[a])!=hh])
        seen.update(p)
    return cycles

def main():
    op=argparse.ArgumentParser();op.add_argument('Cs',nargs='+',type=int);op.add_argument('--g',type=int,choices=[4,28],required=True);op.add_argument('--seconds',type=float,default=180);op.add_argument('--seed',type=int,default=723);op.add_argument('--solver',default=os.environ.get('CADICAL')or shutil.which('cadical')or CADICAL);op.add_argument('--out',type=Path,required=True);args=op.parse_args();args.out.mkdir(parents=True,exist_ok=True)
    for C in args.Cs:
        t0=time.monotonic();g=args.g;hh,br,slots,req=profile(C,g)
        formula,keys,_=build(0,False,required=req,forbidden={(hh[1],hh[0])})
        status='UNKNOWN';models=0
        with tempfile.TemporaryDirectory()as tmp:
            cnf=Path(tmp)/'g.cnf'
            while (rem:=args.seconds-(time.monotonic()-t0))>0:
                formula.save(cnf)
                try:r=subprocess.run([args.solver,'-q',f'--seed={args.seed}',str(cnf)],capture_output=True,timeout=rem)
                except subprocess.TimeoutExpired:break
                if r.returncode==20:status='UNSAT';break
                assert r.returncode==10,(r.returncode,r.stderr)
                vals={int(x)for l in r.stdout.splitlines()if l.startswith(b'v ')for x in l.split()[1:]if int(x)>0}
                es={e for e,v in keys.items()if v in vals}|{hh,br}
                evidence=verify(C,g,es);models+=1
                data={'C':C,'g':g,'source':None,'sink':None,'remaining':0,'edges':sorted(es),'verification':evidence}
                if models==1 or evidence['status']=='VERIFIED':
                    (args.out/f'{evidence["status"]}-g{g}-C{C}.json').write_text(json.dumps(data,indent=2)+'\n')
                if evidence['status']=='VERIFIED':status='VERIFIED';break
                cuts=cyclecuts(C,es,g);assert cuts and all(cuts)
                for c in cuts:formula.clauses.append([-keys[e]for e in c])
        row=dict(C=C,g=g,required_HH_arcs=len(req)//2,n_mod16=(C+(5 if g==4 else 1))%16,arc_variables=len(keys),vars=formula.n,clauses=len(formula.clauses),status=status,models=models,seconds=round(time.monotonic()-t0,2))
        print(json.dumps(row),flush=True)
        with (args.out/'runs.jsonl').open('a')as log:print(json.dumps(row),file=log)

if __name__=='__main__':main()
