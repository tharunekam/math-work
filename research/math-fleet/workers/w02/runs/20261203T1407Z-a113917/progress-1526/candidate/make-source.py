"""Combine verified leaf checks in four top-level groups to limit simultaneous Lean tasks."""
from pathlib import Path
from hashlib import sha256
import json

out=Path(__file__).resolve().parent
work=out.parent
name='oeis-a113917.R1.H2.R1.H1.lean'
base=(work/'fallback'/name).read_text()
assert sha256(base.encode()).hexdigest()=='b2e1c0dd4f5af9b083850f8087953750636f216daca95e277826d0d8a05a65bc'
values=list(map(int,(work/'closure.txt').read_text().splitlines()))
groups=[]
parts=[]

def grouped(vals,depth):
    if depth==8:
        i=len(parts);parts.append(vals)
        return f'part{i}', '(by decide +kernel)'
    mid=len(vals)//2
    left,left_proof=grouped(vals[:mid],depth+1)
    right,right_proof=grouped(vals[mid+1:],depth+1)
    tree=f'(.node {vals[mid]} {left} {right})'
    proof=f'(LookupTree.node_all (by decide +kernel) {left_proof} {right_proof})'
    if depth==2:
        i=len(groups);groups.append((tree,proof))
        return f'group{i}', f'group{i}_checked'
    return tree,proof

top,top_proof=grouped(values,0)
body=[base[:base.index('private def tree : LookupTree :=')].rstrip()]
body.extend(f'private def group{i} : LookupTree :=\n  {tree}' for i,(tree,_) in enumerate(groups))
body.append('private def tree : LookupTree :=\n  '+top)
body.append('private def passes (x : ℕ) : Bool := (successors 6 x).all tree.contains')
for i,(_,proof) in enumerate(groups):
    body.append('set_option maxRecDepth 4096 in\nset_option maxHeartbeats 16000000 in\n'+f'private theorem group{i}_checked : group{i}.all passes = true :=\n  '+proof)
body.append('private theorem all_checked : tree.all passes = true :=\n  '+top_proof)
body.append(base[base.index('theorem closed :'):].rstrip())
src='\n\n'.join(body)+'\n';(out/name).write_text(src);receipt={'target':name[:-5],'candidate_sha256':sha256(src.encode()).hexdigest(),'size_bytes':len(src.encode()),'source_file':str(out/name),'positive_table_sha256':sha256(b''.join((str(x)+'\n').encode() for x in values[1:])).hexdigest(),'extra_zero':True,'parts':len(parts),'groups':len(groups),'group_shape':'2 levels separate 4 equal-count subtrees. The original 256 part checks reappear as leaves inside each of the four proof terms, which independently check all 255 interior pivots using LookupTree.node_all. Exactly 4 subtree audit theorems and one top-level glue theorem.','unchanged_prefix_until_tree':True,'unchanged_final':'After theorem closed, identical to certified fallback.','parent_single_pass_sha256':sha256(base.encode()).hexdigest(),'status':'generated, pending official check'};(out/'grouping.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt))
