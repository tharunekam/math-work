"""Independent infinite-successor and exact-arithmetic audit of the pinned score89 lower forests."""
import hashlib,json
from fractions import Fraction as Q
from pathlib import Path
from reciprocal_obstruction import BULK

def main():
    here=Path(__file__).resolve().parent;folder=here.parent/'lower_menu89';dig=lambda raw:hashlib.sha256(raw).hexdigest()
    file=lambda n:(folder/n).read_bytes()
    raw=file('lower-menu89.json');menu=json.loads(raw);rec=json.loads(file('receipt.json'));sm=json.loads(file('source-manifest.json'))
    assert dig(raw)==rec['menu_sha256'] and dig(file('source-manifest.json'))==rec['source_manifest_sha256'] and dig(file('generate_menu.py'))==rec['generator_sha256']
    pinned=json.loads((here/'lower-inputs.json').read_bytes())
    for name,ids in sm['files'].items():
        buf=file(name);assert buf==pinned[name]['content'].encode() and dig(buf)==ids['sha256']
        assert hashlib.sha1(f'blob {len(buf)}\0'.encode()+buf).hexdigest()==ids['git_blob']==pinned[name]['git_blob']
    old=json.loads((here/'C181-paired-89-audit.json').read_bytes())['actual'];sources=menu['missing_in'];sinks=menu['missing_out']
    assert sources==old['low_in']==rec['incoming'] and sinks==old['low_out']==rec['outgoing']
    tail={a%8:(a,b) for a,b in BULK};head={b%8:(a,b) for a,b in BULK};assert len(tail)==len(head)==8
    phases=[]
    for t in range(61,69):
        phase=json.loads(file(f'phase{t}.json'));rows=menu['phases'][str(t)];assert rows==phase['records'] and len(rows)==16
        assert len({tuple(r['wiring']) for r in rows})==16 and phase['exit_code']==0
        def pf(v):
            a,b=tail[(v-t)%8];return v+b-a if v>=t+a else None
        def pb(v):
            a,b=head[(v-t)%8];return v+a-b if v>=t+b else None
        rawlines=[s.split() for s in file(f'phase{t}.raw.txt').decode().splitlines()];assert len(rawlines)==16
        total=0
        for index,r in enumerate(rows):
            edges=list(map(tuple,r['edges']));D=r['denominator'];succ=dict(edges);pred={b:a for a,b in edges};rawline=rawlines[index]
            assert (int(rawline[0]),int(rawline[1]))==(t,D) and [tuple(map(int,s.split(','))) for s in rawline[2:]]==edges
            assert all(1<=min(e)<=max(e)<=t+15 for e in edges)
            assert len(edges)==len(succ)==len(pred)==t-8
            assert all(a!=b and D%((a-b)*(a+b))==0 for a,b in edges)
            assert sum(Q(1,(a-b)*(a+b)) for a,b in edges)==0
            for v in range(1,t+24):
                assert (pf(v) is not None)+(v in succ)==(v not in sinks)
                assert (pb(v) is not None)+(v in pred)==(v not in sources)
            # Every v>=t+24 has both bulk directions since tail/head initials <=23.
            assert all(pf(v) is not None and pb(v) is not None for v in range(t+24,t+32))
            for span in (144,192,240):
                cut=t+span;entry=[*sources,cut,cut+8,cut+16,cut+1,cut+9];exit=[*sinks,*(cut+3+8*j for j in range(6))]
                assert len(set(entry))==len(set(exit))==15
                seen_edges=set();w=[]
                for e in entry:
                    v=e;seen=set()
                    while v not in exit:
                        assert v not in seen and len(seen)<10000;seen.add(v)
                        u=succ.get(v,pf(v));assert u is not None
                        assert (v,u) not in seen_edges;seen_edges.add((v,u));v=u
                    w.append(exit.index(v))
                assert w==r['wiring'] and set(w)==set(range(15)) and set(edges)<=seen_edges
                for j in range(15):
                    v=exit[j];seen=set()
                    while v not in entry:
                        assert v not in seen and len(seen)<10000;seen.add(v)
                        v=pred.get(v,pb(v));assert v is not None
                    assert w[entry.index(v)]==j
            total+=len(edges)
        phases.append({'t':t,'forests':len(rows),'distinct_wirings':16,'cap_edges_each':t-8,'all_cap_edges':total,
                       'phase_receipt_sha256':dig(file(f'phase{t}.json')),'raw_stdout_sha256':dig(file(f'phase{t}.raw.txt'))})
    print(json.dumps({'owner_commit':sm['owner_commit'],'owner_unchanged_source_hashes':sm['files'],'menu_sha256':dig(raw),'generator_receipt_sha256':dig(file('receipt.json')),
      'source_manifest_sha256':dig(file('source-manifest.json')),'reviewer_sha256':dig(Path(__file__).read_bytes()),
      'interface_low_in':sources,'interface_low_out':sinks,'total_forests':sum(s['forests'] for s in phases),'phases':phases,
      'actual_directed_cap_edges':sum(s['all_cap_edges'] for s in phases),'rational_cost_all_zero':True,'all_positive_vertices_coverage_and_degrees':True,
      'wiring_validation':'Forward and backward traversal of analytic infinite packet successor/predecessor at each of cuts t+144, t+192, t+240; every recorded 15-port permutation reproduced and every lower edge seen.',
      'new_search_run':False,'full_upper_cap':False,'certified_base_orbits':0},indent=2))
if __name__=='__main__':main()
