"""Independently count all orderless compatible pairs containing a physically excluded single host."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import runpy
from types import SimpleNamespace
import tempfile


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for key in ('canonical','universe','single-audit','output'):
        ap.add_argument('--'+key,type=Path,required=True)
    a=ap.parse_args()
    universe=json.loads(a.universe.read_bytes())
    singles=json.loads(a.single_audit.read_bytes())
    if sha256(a.universe.read_bytes()).hexdigest()!=singles['universe_receipt_sha256']:
        raise ValueError('Singleton audit has another universe')
    full={(i,j) for i,j,_,_ in singles['checked']}
    if full!={(i,j)for i,j,_ in universe['single_host_exclusions']}:
        raise ValueError('Audit did not cover every matching single assignment')
    driver=runpy.run_path(str(a.canonical/'screen-one-bose-orbit.py'))
    censuses=Counter();total=0;twice=0;anchor_count=0
    with tempfile.TemporaryDirectory() as temp:
        base=Path(temp)/'base.json';base.write_text(json.dumps(driver['make_base'](323)))
        geom,available=driver['options_after'](base,[])
        driver['options_after'].__globals__['runpy']=SimpleNamespace(run_path=lambda *_args,**_kwargs:geom)
        excluded=defaultdict(dict)
        for orbit,options in available.items():
            for j,(_,_,_,v,aidx) in enumerate(sorted(options,key=lambda x:(x[3],x[4]))):
                signs=[(k//2,k%2)for k in range(4)if (orbit,4*j+k+1)in full]
                if signs:excluded[orbit][(v,aidx)]=signs
        for orbit, choices in excluded.items():
            for (v,aidx),signs in choices.items():
                anchor_count+=1
                h={'orbit':orbit,'vertex_v':list(geom['PG'][v]),'vertex_a':list(geom['PG'][aidx]),'signs':list(signs[0])}
                _,allowed=driver['options_after'](base,[h])
                for other,second in allowed.items():
                    count=4*len(signs)*len(second)
                    both=len(signs)*sum(len(excluded.get(other,{}).get((v0,a0),[]))for _,_,_,v0,a0 in second)
                    total+=count;twice+=both
                    orbit_pair=tuple(sorted([orbit,other]))
                    censuses[(orbit_pair,'ordered')]+=count
                    censuses[(orbit_pair,'both')]+=both
    if twice%2:
        raise ValueError('Order reversal failed to pair excluded/excluded cases')
    count=total-twice//2
    expected=universe['structurally_compatible_pair_matches']-universe['compatible_matches_requiring_both_hosts']
    if count!=expected:
        raise ValueError(f'Inclusion/exclusion count {count} differs from the signature count {expected}')
    reported={tuple(r['orbits']):r for r in universe['per_orbit_pair']}
    per={}
    for pair in sorted({key[0]for key in censuses}):
        result=censuses[pair,'ordered']-censuses[pair,'both']//2
        previous=reported.get(pair,{})
        if censuses[pair,'both']%2 or result!=previous.get('structurally_compatible_matching_pairs',0)-previous.get('requires_joint_host_assignments',0):
            raise ValueError('Per-orbit pair totals differ')
        per[','.join(map(str,pair))]=result
    doc={'sample':323,'canonical_source_commit':'b64214ec2bc8459016e98b38bdd3a4be5cb333ce',
         'universe_sha256':sha256(a.universe.read_bytes()).hexdigest(),'single_audit_sha256':sha256(a.single_audit.read_bytes()).hexdigest(),
         'distinct_signed_excluded_single_hosts':len(full),'underlying_unsigned_host_choices':anchor_count,
         'compatible_ordered_extensions_from_excluded_first_hosts':total,'ordered_extensions_with_both_hosts_excluded':twice,
         'unordered_compatible_pairs_with_at_least_one_excluded_host':count,'per_orbit_pair':per,
         'ambient_completion_proved':False}
    a.output.write_text(json.dumps(doc,sort_keys=True,separators=(',',':'))+'\n')
    print('Independent unordered count:',count,'from',total,'ordered anchored extensions and',twice,'double hits.')


if __name__=='__main__': main()
