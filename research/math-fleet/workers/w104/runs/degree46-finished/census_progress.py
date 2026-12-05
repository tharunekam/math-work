"""Recheck all completed base restrictions and their inverse images in degree 46."""
import argparse,json
from pathlib import Path
from verify_finished import check,norm,known,q,M
P=Path(__file__).resolve().parent
def summarize(indices):
    covered={}
    direct=0;raw=0;additional=0;standard=known()
    def record(s,retained):
        assert s not in covered or covered[s]==retained
        covered[s]=retained
    details=[]
    for i in indices:
        stats=check(P/f'survivors-{i}.csv',P/f'witnesses-{i}.csv')
        direct+=stats['normalized_torus_classes']
        raw+=stats['first_sieve_exclusions'];additional+=stats['additional_six_input_exclusions']
        s=stats['base'];rset={x['torus'] for x in stats['retained']}
        invbase=min((pow(s,-1,q-1)<<j)%(q-1) for j in range(23))
        inverse=set()
        for r in rset:
            d=s+(q-1)*(((r-s)*pow(q-1,-1,q+1))%(q+1))
            u,v=norm(pow(d,-1,M))
            assert u==invbase and (u,v) in standard
            inverse.add(v)
        record(s,rset);record(invbase,inverse)
        details.append(dict(index=i,base=s,inverse_base=invbase,retained=sorted(rset)))
    positive=sum(len(v) for v in covered.values())
    assert all(rs=={r for (s,r) in standard if s==b} for b,rs in covered.items())
    return dict(direct_slices=details,direct_classes=direct,first_sieve_exclusions=raw,additional_six_input_exclusions=additional,verified_additional_input_values=6*additional,covered_bases=len(covered),covered_normalized_classes=2796202*len(covered),covered_four_uniform_orbits=positive,ambient_complete=len(covered)==47)
if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('indices',nargs='+',type=int)
    print(json.dumps(summarize(parser.parse_args().indices),indent=2))
