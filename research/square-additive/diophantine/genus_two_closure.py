"""Iterate exact Hermite residuals on all verified nonbranch rational inputs until the point list stabilizes."""
import argparse,itertools,json,subprocess,sys
from collections import Counter
from hashlib import sha256
from pathlib import Path

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for key in ['census','binary','out']:p.add_argument('--'+key,type=Path,required=True)
    p.add_argument('--previous',type=Path,nargs='+',required=True);p.add_argument('--begin',type=Path,nargs='+',required=True);o=p.parse_args()
    points={};rounds=[];script=Path(__file__).with_name('genus_two_intersections.py')
    def insert(ds):
        old=len(points)
        for i,t,score in ds:
            if (i,t) in points:assert points[i,t]==score
            points[i,t]=score
        return len(points)-old
    for f in o.begin:insert(json.loads(f.read_bytes())['extra_points'])
    rotation=0
    while True:
        rotation+=1;given=Path(str(o.out)+f'-input-{rotation}.json');next_out=Path(str(o.out)+f'-round-{rotation}')
        hist=Counter(i for i,t in points);assert max(hist.values())+9<=18
        ds=[[i,t,sc] for (i,t),sc in sorted(points.items())];given.write_text(json.dumps(dict(extra_points=ds),separators=(',',':'))+'\n')
        subprocess.run([sys.executable,str(script),'--census',str(o.census),'--binary',str(o.binary),'--out',str(next_out),'--previous',*map(str,o.previous),'--extended',str(given),'--maximum-points','18'],check=True)
        r=json.loads(Path(str(next_out)+'.json').read_bytes());assert not r['witnesses']
        n=insert(r['extra_points']);rounds.append(dict(start=len(ds),added=n,input_sha256=sha256(given.read_bytes()).hexdigest(),output_sha256=sha256(Path(str(next_out)+'.json').read_bytes()).hexdigest(),counts=r['counts']))
        if not n:break
    st=dict(seeds=[[f.name,sha256(f.read_bytes()).hexdigest()] for f in o.begin],rounds=rounds,extra_points=[[i,t,c] for (i,t),c in sorted(points.items())])
    Path(str(o.out)+'.json').write_text(json.dumps(st,separators=(',',':'))+'\n');print('fixed point',len(points),'rounds',len(rounds))
if __name__=='__main__':main()
