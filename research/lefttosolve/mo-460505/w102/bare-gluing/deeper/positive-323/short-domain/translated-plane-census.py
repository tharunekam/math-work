"""Screen every unresolved unary short using translated plane closure and forced native shorts."""
import argparse
from collections import Counter
import ctypes
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
from short_census import CHECKER_SHA256, SOURCE_COMMIT, minus, packed, reconstruct_bare, require, save


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ('canonical','geometry','checker','direct','output-directory'):
        parser.add_argument('--'+key,type=Path,required=True)
    a=parser.parse_args()
    require(sha256(a.checker.read_bytes()).hexdigest()==CHECKER_SHA256,'Unrecognized plane class binary')
    source=reconstruct_bare(a.canonical,a.geometry)
    old=json.loads(a.direct.read_bytes())
    require(old['covered_short_hypotheses']==983 and old['separately_tested_short_direction']==1446 and len(old['surviving_direct_directions'])==873,'Unexpected unary domain')
    excluded=set(old['excluded_short_directions'])|{1446}
    prior=sha256(a.direct.read_bytes()).hexdigest()
    short_table=ctypes.c_short*2187
    lib=ctypes.CDLL(str(a.checker.resolve()))
    ptr=ctypes.POINTER
    lib.one_short_pass.argtypes=[ptr(ctypes.c_short),ptr(ctypes.c_short),ptr(ctypes.c_int),ptr(ctypes.c_longlong)]
    lib.one_short_pass.restype=ctypes.c_int
    choices=old['surviving_direct_directions']
    out=a.output_directory;out.mkdir(exist_ok=True,parents=True)
    all_rows = []; hashes = {}
    for start in range(0,len(choices),64):
        chunk=choices[start:start+64]
        path=out / f'planes-{start:04d}-{start+len(chunk):04d}.json'
        if path.exists():
            part=json.loads(path.read_bytes())
        else:
            cases=[]
            for d in chunk:
                data=dict(source);data[d]=data[minus(0,d)]=0
                table=short_table(*(data.get(x,-1)for x in range(2187)))
                rounds=[];implied=set()
                for index in range(1093):
                    updated=short_table(); witness=(ctypes.c_int*7)(); stats=(ctypes.c_longlong*3)()
                    status=lib.one_short_pass(table,updated,witness,stats)
                    round_data={'status':status,'class_counts':list(stats)}
                    rounds.append(round_data)
                    if status:
                        require(status in (1,2,3,4),'Unrecognized translated plane condition')
                        round_data['witness']=list(witness)
                        outcome='TRANSLATED_PLANE_CONTRADICTION'
                        break
                    new=[]
                    for v in range(1,2187):
                        if table[v]==updated[v]:continue
                        require(table[v]==-1 and updated[v]==updated[minus(0,v)]==0,'Unexpected change in forced short closure')
                        if v<minus(0,v):new.append(v)
                    round_data['new_native_directions']=new;implied.update(new)
                    if excluded & implied:
                        round_data['contradicts_previously_excluded_short']=sorted(excluded & implied)
                        outcome='FORCED_SHORT_CONTRADICTION'
                        break
                    if not new:
                        outcome='SURVIVES_TRANSLATED_PLANE_SCREEN'
                        break
                    table=updated
                else:raise ValueError('Monotone short forcing did not terminate')
                cases.append({'short_assumed':d,'outcome':outcome,'rounds':rounds,'inferred_shorts':sorted(implied)})
            part={'sample':323,'source_commit':SOURCE_COMMIT,'function':'one_short_pass','checker_sha256':CHECKER_SHA256,
                  'direct_census_sha256':prior,'separate_singleton_excluded_at':'d42e31c1fb3e546d58d097bb1735dc4cd51351e9',
                  'input_indices_half_open':[start,start+len(chunk)],'host_assignments':[],'cases':cases,'ambient_completion_proved':False}
            save(path,part)
        require(part['direct_census_sha256']==prior and [r['short_assumed']for r in part['cases']]==chunk,'Invalid restored classifications')
        all_rows.extend(part['cases']);hashes[path.name]=sha256(path.read_bytes()).hexdigest()
        print('Checkpoint',start,start+len(chunk),dict(Counter(r['outcome'] for r in part['cases'])),flush=True)
    immediate={r['short_assumed'] for r in all_rows if r['outcome']!='SURVIVES_TRANSLATED_PLANE_SCREEN'}
    rounds=[];known=immediate|excluded
    while True:
        newly=[[r['short_assumed'],min(known.intersection(r['inferred_shorts']))]for r in all_rows
               if r['short_assumed'] not in known and known.intersection(r['inferred_shorts'])]
        if not newly:break
        rounds.append(newly);known.update(d for d,_ in newly)
    result={'sample':323,'source_commit':SOURCE_COMMIT,'checker_sha256':CHECKER_SHA256,'direct_census_sha256':prior,
            'tested_direct_survivors':len(all_rows),'immediate_outcomes':dict(Counter(r['outcome'] for r in all_rows)),
            'implication_propagation_rounds':rounds,'additional_forbidden_shorts':sorted(known-excluded),
            'remaining_short_candidates':sorted(set(choices)-known),'interval_sha256':hashes,'host_assignments':[],
            'scope':'Compiled translated-plane necessary tests and their implications for single short-hypotheses on bare 323.',
            'ambient_completion_proved':False}
    save(out/'planes-complete.json',result)
    print('COMPLETE',result['immediate_outcomes'],'after implication',len(known-excluded),flush=True)


if __name__=='__main__':main()
