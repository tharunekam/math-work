"""Compile a single short native page from the circle-compatible observer shapes."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--four',type=Path,required=True)
    ap.add_argument('--output',type=Path,required=True)
    ap.add_argument('--page',type=int,required=True)
    ap.add_argument('--commit',required=True)
    args=ap.parse_args()
    here=Path(__file__).resolve().parent
    sys.path.insert(0,str(here.parent))
    from check_lean_witnesses import digest, render
    from circular_hints import classify
    packet=here.parent/'sparse-star-certificates.jsonl'
    assert digest(packet)=='6ab13e522c8512e27d27aa0a5691ef1e400f3d5222d0f58c56f64dc673020459'
    full=[json.loads(l) for l in packet.read_text().splitlines()]
    original=(here.parent.parent/'CappedStarBank.lean').read_text()
    subsets=[classify(original,full,k)[1] for k in ('hex','hept')]
    selected=[*subsets[0],*subsets[1]]
    assert [len(u) for u in subsets]==[87,96] and selected==[json.loads(l) for l in (here/'axis-certificates.jsonl').read_text().splitlines()]
    size=8
    count=(len(selected)+size-1)//size
    assert 0<=args.page<count
    records=selected[args.page*size:(args.page+1)*size]
    out=args.output.resolve()
    out.mkdir(parents=True,exist_ok=True)
    env=dict(os.environ,LEAN_PATH=str(out))
    version=subprocess.check_output(['lean','--version'],env=env,text=True).strip()
    assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
    leaf='AxisWitness%02d'%args.page
    sources=[('FourCoefficient',args.four.read_text()),('CappedSparseRows',(here.parent/'CappedSparseRows.lean').read_text()),(leaf,render(leaf,records))]
    segments=[]
    for name,source in sources:
        src=out/(name+'.lean');src.write_text(source)
        cmd=['lean','-j1','-s','65536','-o',name+'.olean',name+'.lean']
        res=subprocess.run(cmd,cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        print('+',' '.join(cmd),'exit',res.returncode,flush=True)
        print(res.stdout,end='',flush=True)
        (out/(name+'.log')).write_text(res.stdout)
        res.check_returncode()
        assert 'warning:' not in res.stdout and 'sorryAx' not in res.stdout
        if name==leaf: assert "'Erdos132.CappedSparseRows."+leaf+".checked' depends on axioms: [propext]" in res.stdout
        segments.append({'module':name,'command':cmd,'source_sha256':digest(src),'exit_status':0,'stdout':res.stdout})
    (out/'receipt.json').write_text(json.dumps({'commit':args.commit,'lean':version,'page':args.page,'pages':count,
        'shape_words':[(r[0],r[1]) for r in records],'modules':segments},indent=2)+'\n')
if __name__=='__main__':main()
