from pathlib import Path
import sys,json,gzip
from collections import Counter
base=Path(__file__).resolve().parent
b=Path(sys.argv[2]) if len(sys.argv)>2 else base/'global-zero-results'
if len(sys.argv)>3:sys.path.insert(0,str(Path(sys.argv[3]).resolve()))
from read_next11_slice import load
root=int(sys.argv[1])
path=b/f'{root}.tsv'
plain=path.read_text() if path.exists() else gzip.decompress(path.with_suffix('.tsv.gz').read_bytes()).decode('ascii')
records={int(i):int(k) for i,k in (l.split() for l in plain.splitlines())}
counts=Counter(); bysize=Counter(); stack=[]; best=[]
def finish():
    global best
    node,depth,possible,size=stack.pop()
    if possible:
        counts['complete_subtrees']+=1
        counts['complete_internal']+=int(size>1)
        bysize[size]+=1
        if not best or size>best[0]:best=[size,node]
    if stack:
        if possible:stack[-1][3]+=size
        else:stack[-1][2]=False
for node,x,n,u,v,_,children in load(root):
    depth=len(x)
    while stack and stack[-1][1]>=depth:finish()
    stack.append([node,depth,records.get(node,0)==15,1])
    if node in records:
        k=records[node]
        counts['states']+=1;counts['without_fermat_guard']+=bool(k&1)
        counts['without_fermat_lower']+=bool(k&4);counts['without_fermat_both']+=(k==15)
        if not children:
            counts['terminals']+=1;counts['without_fermat_terminal_guard']+=bool(k&1)
            counts['without_fermat_complete_terminal']+=(k==15)
while stack:finish()
summary={'root':root,'counts':dict(counts),'largest_size_and_original_id':best,'complete_subtree_size_counts':dict(bysize)}
(b/f'{root}-subtree.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps({k:v for k,v in summary.items() if k!='complete_subtree_size_counts'}),flush=True)
