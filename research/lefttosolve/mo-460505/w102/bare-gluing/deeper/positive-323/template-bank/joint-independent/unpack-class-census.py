"""Recover the fourteen byte-identical checker checkpoints from the compact translated census."""
from collections import Counter
from hashlib import sha256
import argparse
import json
from pathlib import Path


def encoded(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':')).encode() + b'\n'


def write_new(path, data):
    if path.exists():
        if path.read_bytes() != data:
            raise ValueError('Existing output differs at '+str(path))
    else:
        path.write_bytes(data)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('compact',type=Path)
    p.add_argument('destination',type=Path)
    a=p.parse_args()
    doc=json.loads(a.compact.read_bytes())
    if doc['sample']!=323 or doc['compiled_function']!='one_short_pass' or doc['tested_direct_survivors']!=873:
        raise ValueError('Unexpected class corpus')
    a.destination.mkdir(parents=True,exist_ok=True)
    flat=[]
    for d,rounds in doc['rows']:
        expanded=[]
        inferred=set()
        for r in rounds:
            status,counts,values,*conflict=r
            rr={'status':status,'class_counts':counts}
            if status:
                rr['witness']=values
            else:
                rr['new_native_directions']=values
                inferred.update(values)
            if conflict:
                if len(conflict)!=1:
                    raise ValueError('Invalid compact class step')
                rr['contradicts_previously_excluded_short']=conflict[0]
            expanded.append(rr)
        end=expanded[-1]
        outcome='TRANSLATED_PLANE_CONTRADICTION' if end['status'] else ('FORCED_SHORT_CONTRADICTION' if
               'contradicts_previously_excluded_short' in end else 'SURVIVES_TRANSLATED_PLANE_SCREEN')
        flat.append({'short_assumed':d,'outcome':outcome,'rounds':expanded,'inferred_shorts':sorted(inferred)})
    if Counter(r['outcome']for r in flat)!=doc['immediate_outcomes']:
        raise ValueError('Compact outcome totals differ')
    template={k:doc[k]for k in ['sample','source_commit','checker_sha256','direct_census_sha256','host_assignments','ambient_completion_proved']}
    template.update(function=doc['compiled_function'],separate_singleton_excluded_at='d42e31c1fb3e546d58d097bb1735dc4cd51351e9')
    for lo in range(0,len(flat),64):
        hi=min(lo+64,len(flat))
        name=f'planes-{lo:04d}-{hi:04d}.json'
        raw=encoded(dict(template,input_indices_half_open=[lo,hi],cases=flat[lo:hi]))
        if sha256(raw).hexdigest()!=doc['interval_sha256'][name]:
            raise ValueError('Failed to recover the committed byte digest for '+name)
        write_new(a.destination/name,raw)
    complete={k:doc[k] for k in ['additional_forbidden_shorts','ambient_completion_proved','checker_sha256','direct_census_sha256',
                    'host_assignments','immediate_outcomes','implication_propagation_rounds','interval_sha256',
                    'remaining_short_candidates','sample','scope','source_commit','tested_direct_survivors']}
    result=encoded(complete)
    write_new(a.destination/'planes-complete.json',result)
    print('Reconstructed fourteen interval hashes and the completeness receipt SHA-256',sha256(result).hexdigest())


if __name__=='__main__':main()
