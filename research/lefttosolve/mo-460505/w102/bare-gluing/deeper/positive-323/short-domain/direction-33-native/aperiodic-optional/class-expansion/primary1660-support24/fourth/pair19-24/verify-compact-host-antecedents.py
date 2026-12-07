"""Check that every compact signed witness is compelled by the corresponding native tables."""
from pathlib import Path
import itertools
import json
import runpy
import sys

def main():
    here=Path(__file__).resolve().parent
    helper=here/'verify-first-59.py'
    if not helper.exists():helper=here.parent/'verify-first-59.py'
    G=runpy.run_path(str(helper))
    load=G['load']; canon=G['canonical']
    packet,roster,bank,source=map(load,sys.argv[1:5])
    base=G['bare_table'](source['catalogue'])
    original={canon(d,t) for d,t in base.items()}
    tables=G['native_rows'](bank,roster['native_tables'])
    assert tables==roster['native_tables']
    rows=[]
    for k in range(0,1201,100):
        rows.extend(load(Path(sys.argv[5])/f'direct-{k:04d}.json')['records'])
    count=0
    for w in packet['worlds']:
        expected=[r['keys'] for r in rows if r['world']==w['world'] and r['record']['status']=='no_direct_contradiction']
        assert expected==[r['keys'] for r in w['geometry']['results']]
        for leaf in w['compact']:
            fixed=original|{canon(d,t) for key in leaf['keys'] for d,t in tables[key]}
            assert all(canon(d,t) in fixed for d,t in leaf['extra'])
            count+=1
    print(json.dumps({'physically_crossed_signed_native_choices':count,'worlds':[r['world'] for r in packet['worlds']]}))
if __name__=='__main__':main()
