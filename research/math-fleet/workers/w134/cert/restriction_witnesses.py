"""Produce and re-evaluate every 15-point truth assignment for the exact H2 restrictions."""
from argparse import ArgumentParser
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import sys,subprocess,json
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from geometric_cnf import instance
vs,rows=instance()

def restricted(skip):
    banned={i for i,v in enumerate(vs,1) if skip in (v[1:] if v[0]=='color' else v[2:])}
    return [r for _,r in rows if all(abs(x) not in banned for x in r)]

def verify(data):
    assert data['variable_count']==len(vs) and len(data['witnesses'])==16
    for i,d in enumerate(data['witnesses']):
        rr=restricted(i);assert i==d['removed_vertex'] and d['clauses']==len(rr)
        mask=int(d['true_variables_hex_lsb_is_id_1'],16)
        assert all(any(bool(mask&(1<<(abs(x)-1)))==(x>0) for x in r) for r in rr)

def witness(i,solver):
    rr=restricted(i)
    dimacs='p cnf '+str(len(vs))+' '+str(len(rr))+'\n'+''.join(' '.join(map(str,r))+' 0\n' for r in rr)
    run=subprocess.run([str(solver),'--plain','--stabilizeonly','--no-chrono'],input=dimacs,capture_output=True,text=True)
    assert run.returncode==10
    model=[x for line in run.stdout.splitlines() if line.startswith('v ') for x in map(int,line[2:].split()) if x]
    assert {abs(x) for x in model}==set(range(1,len(vs)+1))
    mask=sum(1<<(x-1) for x in model if x>0)
    return {'removed_vertex':i,'clauses':len(rr),'true_variables_hex_lsb_is_id_1':hex(mask)}

if __name__=='__main__':
    p=ArgumentParser(description=__doc__);p.add_argument('witness_file',type=Path);p.add_argument('--solver',type=Path);a=p.parse_args()
    if a.solver:
        with ThreadPoolExecutor(2) as pool:
            data={'variable_count':len(vs),'witnesses':list(pool.map(lambda i:witness(i,a.solver),range(16)))}
        verify(data);a.witness_file.write_text(json.dumps(data,indent=2)+'\n')
    verify(json.loads(a.witness_file.read_text()))
    print('Verified all 16 full assignments against every retained signed clause.')
