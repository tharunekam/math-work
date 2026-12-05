"""Cross-check the signed native host union with the original Python native-plane generator."""
import argparse
import base64
import hashlib
import json
from pathlib import Path
import runpy
import tempfile
import zlib


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for k in ('canonical','physical','pos','prior','current','expected','frontier','output'):
        ap.add_argument('--'+k,type=Path,required=True)
    a=ap.parse_args()
    phys=runpy.run_path(str(a.physical))
    read,arms,neg,val=[phys[k] for k in ('read','arms','neg','val')]
    V=2187
    short=a.pos/'short-domain'
    more=bytearray(phys['blob'](read(short/'general-pairs-third-forbidden-sums.json')))
    vector=phys['blob'](read(short/'vector-1297-forbidden-sums.json'))
    assert not any(x&y for x,y in zip(more,vector))
    for j,x in enumerate(vector):
        more[j]|=x
    for axis,t in [(116,445),(140,446),(161,662),(482,1745),(912,645),(949,646)]:
        for d in arms(axis,t):
            k=d*V+t
            assert not val(more,k)
            more[k//8]|=1<<(k%8)
    assert sum(x.bit_count() for x in more)==2052
    front=read(a.frontier)
    bare=dict(front['bare'])
    inferred={(r['support'],r['signed_id']):r['forced_signed_orbits'] for r in front['follow']}
    prior,current=read(a.prior)['per_support'],read(a.current)['per_support']
    def unpack(row):
        return {k:zlib.decompress(base64.b64decode(v)) for k,v in row['bitmaps'].items()}
    driver=runpy.run_path(str(a.canonical/'screen-one-bose-orbit.py'))
    with tempfile.TemporaryDirectory() as tmp:
        path=Path(tmp)/'root.json'
        path.write_text(json.dumps(driver['make_base'](323)))
        g,choices=driver['options_after'](path,[])
    pg=[sum(x*3**(6-i) for i,x in enumerate(v))for v in g['PG']]
    possible=bytearray((V**2+7)//8)
    totals=dict(original=0,live=0,dormant=0,positive=0,incremental_hits=0,newly_removed=0)
    per=[]
    for i,choice in sorted(choices.items()):
        old,now=unpack(prior[i]),unpack(current[i])
        hole=pg[g['holes'][i]]
        native=[(pg[k],bare[pg[k]])for k in g['names'](g['Gs'][i])if pg[k]!=hole]
        assert len(native)==3 and len({t for _,t in native})==1
        cells=set()
        for j,(_,shape,_,vi,ai) in enumerate(sorted(choice,key=lambda row:row[3:])):
            v,b=pg[vi],pg[ai]
            shorts={(pg[k],0) for k in g['names'](shape)}
            for k in range(4):
                bit=4*j+k
                t=neg[b] if k//2 else b
                u=neg[v] if k%2 else v
                facts=shorts|{(x,t) for x in arms(hole,t)}|{(x,u) for x in arms(b,u)}
                assert len(facts)==10
                hit=any(val(more,x*V+y) for x,y in facts)
                inferred_hit=any(val(more,x*V+y) for d,y in inferred.get((i,bit+1),[]) for x in arms(d,y))
                was=bool(val(old['live_after_all'],bit))
                accepted=was and not hit and not inferred_hit
                dormant=accepted and bool(val(old['live_dormant'],bit))
                assert bool(val(now['live_after_all'],bit))==accepted and bool(val(now['live_dormant'],bit))==dormant
                assert bool(val(now['raw_added_mask'],bit))==hit
                totals['original']+=1
                totals['incremental_hits']+=hit
                totals['newly_removed']+=was and not accepted
                if accepted:
                    totals['live']+=1;totals['dormant']+=dormant;totals['positive']+=not dormant
                    full=facts|set(native)
                    assert len(full)==len(set(x for x,_ in full))==13
                    for x,y in full:
                        p=V*x+y
                        cells.add(p)
                        possible[p//8]|=1<<(p%8)
        per.append({'native_support':i,'distinct_cells':len(cells),'distinct_short_cells':sum(k%V==0 for k in cells)})
    receipt=read(a.expected)
    assert possible==phys['blob'](receipt) and per==receipt['per_support']
    assert totals==dict(original=167076,live=71975,dormant=71460,positive=515,incremental_hits=426,newly_removed=157)
    sha=hashlib.sha256(possible).hexdigest()
    assert sha==receipt['bitmask_sha256']=='2a41a3efaa8fdbab8c9c1c14b73fdda775c1ef58a3068b1e677cc140ad9b6563'
    out={'sample':323,'original_native_driver':'b64214ec2bc8459016e98b38bdd3a4be5cb333ce','totals':totals,'all_possible_bytes_match':True,'bitmask_sha256':sha,'native_cell_visits':totals['live']*13,
         'distinct_possible_cells':sum(x.bit_count()for x in possible),'per_support':per,'ambient_solution':False}
    a.output.write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(json.dumps(totals))

if __name__=='__main__':
    main()
