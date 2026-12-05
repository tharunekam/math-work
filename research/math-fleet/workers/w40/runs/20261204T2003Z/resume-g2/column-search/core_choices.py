"""Pick the cheapest verified original or rotated proof and clause deletion order per cell."""
import argparse,json,hashlib,lzma
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__);p.add_argument('trees',type=Path);p.add_argument('rotated',type=Path)
p.add_argument('baseline',type=Path);p.add_argument('rarity',type=Path);p.add_argument('rotcores',type=Path)
p.add_argument('out',type=Path);a=p.parse_args()
records=[q.read_text().splitlines() for q in (a.trees,a.rotated,a.baseline,a.rarity,a.rotcores)]
rows=[];trees=[];tags=[0,0,0];members=decisions=0
for index,(normal,rot,x,y,z) in enumerate(zip(*records,strict=True)):
    options=[]
    for tag,proof,rs in [(0,normal,x),(1,normal,y),(2,rot,z)]:
        fields=proof.split();n=int(fields[3]);ids=sorted(map(int,rs.split()))
        opt=(len(ids)*(n+1),n,len(ids),tag);options.append((opt,ids,proof))
    (cost,n,k,tag),ids,proof=min(options)
    tags[tag]+=1;members+=k;decisions+=n;rows.append(' '.join(map(str,ids)));trees.append(proof)
a.out.mkdir(exist_ok=True,parents=True);rec={}
for name,lines in [('cores',rows),('trees',trees)]:
    data=('\n'.join(lines)+'\n').encode();dest=a.out/(name+'.txt');dest.write_bytes(data)
    rec[name]=hashlib.sha256(data).hexdigest()
(a.out/'choice.json').write_text(json.dumps(dict(cells=len(trees),clause_memberships=members,split_decisions=decisions,terminals=decisions+len(trees),choice_histogram=tags,plaintext_sha256=rec),indent=2)+'\n')
