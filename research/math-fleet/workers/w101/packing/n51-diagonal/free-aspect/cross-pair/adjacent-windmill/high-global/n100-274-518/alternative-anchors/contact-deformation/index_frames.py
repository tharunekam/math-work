"""Index geometrically checked frame spectra by their panel multisets."""
from pathlib import Path
from collections import Counter,defaultdict
import gzip,json,hashlib,sys,os
root=Path(__file__).resolve().parent
start,end=map(int,sys.argv[1:3])
directory=root/'orientation-results'
sources={}; packs=defaultdict(dict); stats=Counter()
seen_offsets=set(); limit=[]
for path in sorted(directory.glob('scanned-*.json*')):
    if not (path.name.endswith('.json.gz') or path.name.endswith('.json')):continue
    off=int(path.name.split('-')[1])
    if not(start<=off<end) or off in seen_offsets:continue
    raw=path.read_bytes()
    if path.suffix=='.gz':raw=gzip.decompress(raw)
    data=json.loads(raw);seen_offsets.add(off)
    sources[path.name]=[hashlib.sha256(raw).hexdigest(),len(data['checked']),len(data['capped'])]
    stats['graphs']+=len(data['checked'])
    for rep,side,total,examined in data['capped']:limit.append([rep,side,total,examined])
    for target,rows in data['panels'].items():
        s=int(target);di=packs[s]
        for index,(rep,tiles) in enumerate(rows):
            ids=tuple(sorted(t[0] for t in tiles))
            if ids in di:continue
            assert sum(k*(k+1) for k in ids)==s*s
            # Independent scan of every distinct contact-derived frame, including
            # multisets with repeated effective shapes. Every vertical slab is
            # filled from zero to s without overlaps or holes.
            bounds=sorted({t[1] for t in tiles}|{t[1]+t[3] for t in tiles})
            assert bounds[0]==0 and bounds[-1]==s
            for k,x,y,w,h in tiles:assert (min(w,h),max(w,h))==(k,k+1)
            for x in bounds[:-1]:
                col=sorted((t[2],t[2]+t[4]) for t in tiles if t[1]<=x<t[1]+t[3])
                assert col[0][0]==0 and col[-1][1]==s and all(a[1]==b[0] for a,b in zip(col,col[1:]))
            di[ids]=[path.name,index,rep]
if set(range(start,end,50))!=seen_offsets:
    raise SystemExit('await source offsets '+str(sorted(set(range(start,end,50))-seen_offsets)))
summary={'range':[start,end],'sources':sources,'capped':limit,'graphs':stats['graphs'],'sides':{}}
for side,idx in packs.items():
    new=[(ids,row) for ids,row in idx.items() if len(ids)==len(set(ids))]
    summary['sides'][side]={'multisets':len(idx),'distinctLabelSets':len(new),'smallestMaximum':min((max(k) for k,j in new),default=None)}
    items=[[list(labels),*record] for labels,record in idx.items()]
    buf=(json.dumps(items,separators=(',',':'))+'\n').encode()
    stem=f'frame-index-{side}-{start:04d}-{end:04d}.json.gz'
    (directory/stem).write_bytes(gzip.compress(buf,compresslevel=4,mtime=0))
    summary['sides'][side]['indexSha256']=hashlib.sha256(buf).hexdigest()
(direct:=directory/f'frame-summary-{start:04d}-{end:04d}.json').write_text(json.dumps(summary,separators=(',',':'))+'\n')
print('RESULT',json.dumps({k:v if k not in ['capped','sources'] else len(v) for k,v in summary.items()}),flush=True)
