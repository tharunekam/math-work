"""Produce independently checked graph-native RUP cores for the surviving profiles."""
import argparse
import json
import subprocess
import sys
from pathlib import Path
from critical_rup_replay import core_actions


def survivors():
    standard=Path(__file__).with_name('critical-lower-sat.json')
    for case in sorted(json.loads(standard.read_text())['cases']):
        spec=case.split('-')
        if spec[0] not in ('n11','n12','n13') or len(spec)!=5:continue
        sizes=[int(v.split('x')[0]) for v in spec[1:]]
        if max(sizes)<=4 and sizes.count(1)<=1:yield case


def trials(cnf, work, solver, checker, direct, max_seconds):
    N=int(cnf.open().readline().split()[-1]); options=[]
    for kind in ('cadical','dpll'):
        proof=work/(cnf.stem+'.'+kind+'.lrat')
        if kind=='cadical':
            cmd=[solver,'-q','--lrat','--no-binary',cnf,proof]; expected=20
        else:
            cmd=[sys.executable,direct,cnf,proof];expected=0
        try:
            run=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=max_seconds)
            if run.returncode!=expected:continue
            verification=subprocess.run([checker,cnf,proof],capture_output=True,text=True,check=True)
            if 'c VERIFIED' not in verification.stdout.splitlines():continue
            checked=proof.with_suffix('.verified');checked.write_text(verification.stdout)
            with proof.open() as f:rules=core_actions(f,N)
        except (subprocess.TimeoutExpired,ValueError):continue
        leaves={k for _,hs in rules for k in hs if k<N}
        options.append((len(rules),len(leaves),proof))
    if not options:raise ValueError('No independently checked RUP proof')
    return min(options)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('outdir',type=Path); p.add_argument('--solver',required=True,type=Path);p.add_argument('--checker',required=True,type=Path)
    p.add_argument('--n',type=int,choices=(11,12,13));p.add_argument('--case');p.add_argument('--limit',type=float,default=45);p.add_argument('--dpll-seconds',type=float,default=12)
    opts=p.parse_args();opts.outdir.mkdir(parents=True,exist_ok=True);base=Path(__file__).resolve().parent
    for case in survivors():
        if opts.n and not case.startswith(f'n{opts.n}-'):continue
        if opts.case and opts.case!=case:continue
        work=opts.outdir/case;work.mkdir(exist_ok=True)
        marker=work/'result.json'
        if marker.exists():print('cached',case,flush=True);continue
        cnf=work/(case+'.cnf'); name='Direct'+''.join(case.split('-')).replace('n','N',1)
        if not cnf.exists():
            for independent in (False,True):
                call=[sys.executable,base/'direct_graph_profiles.py',case,work,'--limit',str(opts.limit)]
                if not independent:call.append('--no-independence')
                res=subprocess.run(call,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
                if res.returncode==0:break
                print(case,'failed attempt',res.stdout[-220:],flush=True)
            if not cnf.exists():continue
        try:
            steps,leaves,proof=trials(cnf,work,opts.solver,opts.checker,base/'direct_rup.py',opts.dpll_seconds)
        except ValueError as ex:
            print(case,str(ex),flush=True);continue
        cmd=[sys.executable,base/'direct_core_lean.py',cnf.with_suffix('.json'),cnf,proof,work/(name+'.lean'),'--namespace','W868.'+name]
        subprocess.run(cmd,check=True,stdout=subprocess.PIPE)
        meta=json.loads((work/(name+'.leaves.json')).read_text())
        result={'case':case,'module':name,'certificate':proof.name,'steps':steps,'leaves':leaves,'counts':meta['leaf_counts'],'sha256':meta['dimacs_sha256'],'proof_sha256':meta['proof_sha256']}
        marker.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True)


if __name__=='__main__':
    main()
