"""Re-derive the geometry, check three LRAT proofs, and verify all finite controls."""
import gzip
import hashlib
import json
import shutil
import subprocess
import sys
from pathlib import Path
from model import corner,pair,rectangle,model_run
from vectors import report

ROOT=Path(__file__).resolve().parent
def corners():
    return [rectangle(0,17,0,17),rectangle(0,17,18,35),
            rectangle(18,35,0,17),rectangle(18,35,18,35)]

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def verify_lr(key, groups, caps, ref, denied=()):
    base=ROOT/'runs'
    case=model_run(key,groups,caps,denied=denied)
    assert (case['variables'],case['clauses'])==(ref['variables'],ref['clauses'])
    cnf=base/(key+'.cnf'); proof=base/(key+'.lrat')
    assert digest(cnf)==ref['cnf_sha256']
    with gzip.open(ROOT/'proofs'/(key+'.lrat.gz'),'rb') as src, proof.open('wb') as dst:
        shutil.copyfileobj(src,dst)
    assert digest(proof)==ref['proof_sha256']
    result=subprocess.run(['node',str(ROOT/'check_lrat.mjs'),str(cnf),str(proof)],
                          check=True,stdout=subprocess.PIPE,encoding='utf-8')
    checked=json.loads(result.stdout)
    assert checked['empty'] is True and checked['derived']==ref['rup_steps']
    print(key,'passed',ref['clauses'],'clauses,',checked['derived'],'independently checked steps',flush=True)

def physical(item, groups, caps):
    used=set()
    for row,col,i,j in item['tiles']:
        assert 0<=row<=32 and 0<=col<=32 and i in (0,2) and j in (0,2)
        r,c=row+i,col+j
        dr=1 if i==0 else -1
        dc=1 if j==0 else -1
        tile={(r,c),(r+dr,c),(r+2*dr,c),(r,c+dc),(r,c+2*dc)}
        assert len(tile)==5 and tile.isdisjoint(used)
        used.update(tile)
    holes=[group-used for group in groups]
    assert [sorted(a) for a in holes]==[sorted(map(tuple,a)) for a in item['holes_by_group']]
    assert all(len(a)<=cap for a,cap in zip(holes,caps))
    return [len(a) for a in holes]

def verify_controls():
    cs=json.loads((ROOT/'controls.json').read_bytes())
    patterns=set()
    for k in range(4):
        case=cs['corner17-pattern'+str(k)]
        assert physical(case,*corner(17))==[2]
        patterns.add(tuple(sorted(map(tuple,case['holes_by_group'][0]))))
    assert patterns=={((0,0),(0,2)),((0,0),(2,0)),((2,3),(3,0)),((0,3),(3,2))}
    assert physical(cs['depth11-22'],*pair(11,11))==[2,2,3]
    reg,_=pair(17,17)
    assert physical(cs['pair17-2-3-c0'],reg,[2,3,0])==[2,3,0]
    print('Six explicit unrestricted local boards verified.',flush=True)

def cutoff():
    cfg=json.loads((ROOT/'cutoff.json').read_bytes())
    a=model_run(cfg['case'],corners(),cfg['caps'])
    assert (a['variables'],a['clauses'])==(cfg['variables'],cfg['clauses'])
    cnf=ROOT/'runs'/(cfg['case']+'.cnf')
    assert digest(cnf)==cfg['cnf_sha256']
    if len(sys.argv)>1:
        if len(sys.argv)!=3 or sys.argv[1]!='--retry-cutoff':
            raise SystemExit('Optional usage: python -B replay.py --retry-cutoff PATH_TO_CADICAL')
        p=subprocess.run([sys.argv[2],'-c',str(cfg['conflict_limit']),'--seed=0','-n',str(cnf)],
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='ascii',errors='replace')
        (ROOT/'runs'/'retry-cutoff.log').write_text(p.stdout,encoding='utf-8')
        print('Optional bounded retry returned',p.returncode,'(0 unknown, 10 SAT, 20 UNSAT).')
        assert p.returncode in (0,10,20)
    print('First bounded unresolved geometry regenerated:',cfg['variables'],cfg['clauses'],flush=True)

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Omit the -O flag or PYTHONOPTIMIZE.')
    refs=json.loads((ROOT/'reference.json').read_bytes())
    verify_lr('corner9-proof',corner(9)[0],[1],refs['corner9-proof'])
    verify_lr('depth12-proof',*pair(12,12),refs['depth12-proof'])
    verify_lr('four2332-proof',corners(),[2,3,3,2],refs['four2332-proof'])
    exclusion=[[(2,3),(3,0)],[(0,3),(3,2)],[(0,0),(0,2)],[(0,0),(2,0)]]
    verify_lr('corner17-patterns-proof',*corner(17),refs['corner17-patterns-proof'],denied=exclusion)
    verify_controls()
    aggregates,rays=report()
    assert [len(x) for x in aggregates]==[330,217,215]
    assert [len(x) for x in rays]==[5148,3266,2088,1906]
    cutoff()
    print('All four refutations and six positive local controls passed.')
