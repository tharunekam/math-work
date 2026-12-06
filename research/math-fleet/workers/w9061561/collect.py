"""Check all reported shard ranges, independent detector receipts, and witness arithmetic."""
import argparse,json,hashlib
from pathlib import Path
from partition import N,bounds
from scan import FIRST,STOP,witness,WIDE,INDEPENDENT
def main():
    parser=argparse.ArgumentParser();parser.add_argument('root',type=Path);parser.add_argument('output',type=Path)
    a=parser.parse_args(); allhits=[];manifest=[];refs=set()
    for idx in range(N):
        files=list(a.root.rglob(f'shard-{idx}.json'));assert len(files)==1,(idx,files)
        raw=files[0].read_bytes();r=json.loads(raw);lo,hi=bounds(idx)
        assert r['scope']==[lo,hi] and r['status']=='passed' and r['low_control_hits']>0
        assert r['high_control']==[witness(153373459223)]
        assert r['pins']['wide']['source_git_blob']==WIDE and r['pins']['independent']['source_git_blob']==INDEPENDENT
        refs.add(r['source_commit']);n=lo
        for chunk in r['checked']:
            assert chunk['lo']==n<=chunk['hi']<=hi and chunk['indices']==chunk['hi']-n+1
            assert chunk['wide']['exit']==chunk['independent']['exit']==0
            h=chunk['hits'];assert all(n<=v[0]<=chunk['hi'] and v==witness(v[0]) for v in h)
            assert [v[0] for v in h]==sorted({v[0] for v in h})
            allhits.extend(h);n=chunk['hi']+1
        assert n==hi+1
        manifest.append({'shard':idx,'lo':lo,'hi':hi,'sha256':hashlib.sha256(raw).hexdigest()})
    assert len(refs)==1 and None not in refs
    assert [r[0] for r in allhits]==sorted({r[0] for r in allhits})
    a.output.write_text(json.dumps({'status':'passed','source':refs.pop(),'first':FIRST,'last':STOP,'checked_indices':STOP-FIRST+1,'hits':allhits,'receipts':manifest},indent=2)+'\n')
if __name__=='__main__':main()
