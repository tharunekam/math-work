"""Re-evaluate the compiled status, witness and forced-short list behind every new rejection."""
import argparse
import ctypes
from hashlib import sha256
import json
from pathlib import Path
import runpy
import sys

sys.dont_write_bytecode = True


def demand(ok, message):
    if not ok:
        raise ValueError(message)


def read(p):
    return json.loads(p.read_bytes())


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('canonical','geometry','binary','direct','translated','output'):
        parser.add_argument('--'+name,type=Path,required=True)
    args=parser.parse_args()
    control=runpy.run_path(str(Path(__file__).absolute().with_name('check-native-host-masks.py')))
    direct=read(args.direct)
    census=read(args.translated)
    groups, archive=control['translated_groups'](args.translated,direct,digest(args.direct))
    expected=census['additional_forbidden_shorts']
    demand(census['source_commit']=='b64214ec2bc8459016e98b38bdd3a4be5cb333ce' and digest(args.binary)==census['checker_sha256']==
           '9fbfb6803f5eccec9aedb331b36b5b53115e0ca432a5ed960a492ec2bf4a3862','Unrecognized source and compiled checker')
    trials={}
    for name in archive['translated_interval_sha256']:
        for r in read(args.translated.with_name(name))['cases']:
            if r['short_assumed'] in expected:trials[r['short_assumed']]=r
    demand(sorted(trials)==expected,'Missing short rejection')
    sys.path.insert(0,str(args.geometry.resolve()))
    from verify_wide import source_table,neg
    bare=source_table(args.canonical,323)
    so=ctypes.CDLL(str(args.binary.resolve()))
    ptr=ctypes.POINTER
    so.one_short_pass.argtypes=[ptr(ctypes.c_short),ptr(ctypes.c_short),ptr(ctypes.c_int),ptr(ctypes.c_longlong)]
    so.one_short_pass.restype=ctypes.c_int
    array=ctypes.c_short*2187
    history=[]
    initial=set(direct['excluded_short_directions'])|{1446}
    for d,r in sorted(trials.items()):
        data=dict(bare)
        demand(d not in data and neg(d) not in data,'Tested direction already decided')
        data[d]=data[neg(d)]=0
        initial_table=array(*(data.get(i,-1) for i in range(2187)))
        trial_steps=[]
        for first in r['rounds']:
            updated=array()
            witness=(ctypes.c_int*7)()
            counts=(ctypes.c_longlong*3)()
            status=so.one_short_pass(initial_table,updated,witness,counts)
            demand(first['status']==status and first['class_counts']==list(counts),'Translated class statistics or status differ')
            step={'status':status,'class_counts':list(counts)}
            if status:
                demand(list(witness)==first['witness'],'Different classified obstruction')
                step['witness']=list(witness)
            else:
                more=[]
                for i in range(1,2187):
                    if updated[i]==initial_table[i]:continue
                    demand(updated[i]==updated[neg(i)]==0 and initial_table[i]==-1,'A purported short is not a new fact')
                    if i<neg(i):more.append(i)
                demand(more==first['new_native_directions'],'Different inferred short directions')
                step['new_native_directions']=more
                initial_table=updated
            trial_steps.append(step)
        history.append({'assumed_short':d,'outcome':r['outcome'],'computed_rounds':trial_steps})
    certified=set(initial)
    for r in history:
        if r['outcome']=='TRANSLATED_PLANE_CONTRADICTION':
            demand(r['computed_rounds'][-1]['status'] in (1,2,3,4),'No final contradiction')
            certified.add(r['assumed_short'])
        if r['outcome']=='FORCED_SHORT_CONTRADICTION':
            union=set().union(*(set(s.get('new_native_directions',[])) for s in r['computed_rounds']))
            demand(bool(initial&union),'No originally proven nonshort direction was forced')
            certified.add(r['assumed_short'])
    for batch in census['implication_propagation_rounds']:
        additions=set()
        for d,target in batch:
            trial=next(r for r in history if r['assumed_short']==d)
            forced=set().union(*(set(s.get('new_native_directions',[]))for s in trial['computed_rounds']))
            demand(target in certified and target in forced,'Implication missing in actual checker replay')
            additions.add(d)
        certified.update(additions)
    demand(sorted(certified-initial)==expected,'A depended-on short lacks a replay')
    result={'sample':323,'canonical_source_commit':census['source_commit'],'compiled_checker_sha256':digest(args.binary),
            'plane_census_sha256':digest(args.translated),'new_rejections_replayed':len(history),
            'rounds_recomputed':sum(len(x['computed_rounds']) for x in history),'records':history,
            'replayed_classes':{k:sorted(v)for k,v in groups.items()},'ambient_completion_proved':False}
    args.output.write_text(json.dumps(result,sort_keys=True,separators=(',',':'))+'\n')
    print('Independently reproduced compiled rejection for',len(history),'directions and',result['rounds_recomputed'],'rounds')


if __name__=='__main__':
    main()
