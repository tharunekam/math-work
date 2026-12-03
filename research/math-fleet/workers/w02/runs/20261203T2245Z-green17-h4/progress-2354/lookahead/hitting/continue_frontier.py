"""Continue full-target feasibility from a frozen exact hitting-set frontier."""
from pathlib import Path
from time import monotonic
from collections import Counter
import json,subprocess,sys,os,hashlib
ROOT=Path(__file__).resolve().parent
def partition(frontier):
    prefix=frontier['assumptions'][:]
    exhausted=[];pending_siblings=[]
    for f in frontier['frames']:
        candidates=f['candidates'];i=f['chosen']
        assert 0<=i<len(candidates) and len(set(candidates))==len(candidates)
        def child(j):return prefix+[-v for v in candidates[:j]]+[candidates[j]]
        exhausted.extend(child(j) for j in range(i))
        pending_siblings.append([child(j) for j in range(i+1,len(candidates))])
        prefix=child(i)
    return exhausted,[prefix]+[c for group in reversed(pending_siblings) for c in group]
def main():
    run_name, formula, seconds = sys.argv[1],Path(sys.argv[2]).resolve(),int(sys.argv[3])
    path=ROOT/run_name;path.mkdir(exist_ok=True)
    state=path/'state.json'
    if state.is_file(): data=json.loads(state.read_text())
    else:
        f=json.loads((ROOT/'base-frontier/last-frontier.json').read_text())
        done,pending=partition(f)
        data={'original':'h4.cnf','certified':False,'initial_externally_exhausted':done,
              'pending':pending,'complete_subcube_runs':[],'iterations':[]}
    executable=Path(os.environ.get('H4_SOLVER_BIN',ROOT/'hitting')).resolve()
    ident={'name':executable.name,'sha256':hashlib.sha256(executable.read_bytes()).hexdigest()}
    formula_sha=hashlib.sha256(formula.read_bytes()).hexdigest()
    goal=monotonic()+seconds
    while data['pending'] and goal-monotonic()>1.5:
        c=data['pending'].pop(0)
        lim=max(1,int(goal-monotonic()))
        i=len(data['iterations'])
        (path/'current-cube.txt').write_text(' '.join(map(str,c))+'\n')
        with (path/f'run-{i:04}.log').open('w') as out:
            res=subprocess.run([str(executable),str(formula),str(lim),'cube','current-cube.txt'],cwd=path,stdout=out,timeout=lim+5)
        rec={'formula':formula.name,'formula_sha256':formula_sha,'solver':ident,'cube':c,'exit':res.returncode,'log':f'run-{i:04}.log'}
        if res.returncode==20:data['complete_subcube_runs'].append(rec)
        elif res.returncode==0:
            f=json.loads((path/'last-frontier.json').read_text())
            assert f['assumptions']==c
            dones,next_pending=partition(f)
            rec['exhausted_siblings']=dones
            data['pending']=next_pending+data['pending']
        elif res.returncode==10:
            data['model_log']=rec['log']
            data['iterations'].append(rec)
            state.write_text(json.dumps(data,separators=(',',':'))+'\n')
            break
        else:raise RuntimeError(res.returncode)
        data['iterations'].append(rec)
        temp=path/'state.new';temp.write_text(json.dumps(data,separators=(',',':'))+'\n');temp.replace(state)
    print(json.dumps({'completed_runs':len(data['complete_subcube_runs']),'initial_completed':len(data['initial_externally_exhausted']),
           'pending':len(data['pending']),'iterations':len(data['iterations'])}))
if __name__=='__main__':main()
