"""Generate sound input descriptors and physical cut trees for the p00 capsule."""
import itertools
import json
import sys
from pathlib import Path
from measure import decode, digest, deltas, read_artifact, varint
from classify_inputs import shape, hv

def zig(x):
    return 2*x if x>=0 else -2*x-1

def cut_tree(cells, shapes, incident):
    rows=[]
    max_depth=0
    def visit(remaining,occupied,depth):
        nonlocal max_depth
        max_depth=max(max_depth,depth)
        if not remaining:raise ValueError("mask has a physical counterexample")
        best=None
        for p in sorted(remaining):
            legal=[t for t in incident[p] if not (shapes[t]&occupied)]
            if best is None or len(legal)<len(best[1]):best=p,legal
            if not legal:break
        p,options=best
        rows.append(cells.index(p))
        for t in options:
            visit({q for q in remaining if not (shapes[t]>>q)&1}, occupied|shapes[t],depth+1)
    visit(set(cells),0,0)
    # Second verifier starts from the full mask and only trusts the next selected
    # target index. It enumerates all possible incident tile choices itself.
    pos=0
    def check(occupied):
        nonlocal pos
        p=cells[rows[pos]];pos+=1
        assert not (occupied>>p)&1
        for t in incident[p]:
            if not (occupied&shapes[t]):check(occupied|shapes[t])
    check(0)
    assert pos==len(rows) and max(rows)<256
    return bytes(rows),max_depth

def main():
    packet,wire,out=map(Path,sys.argv[1:])
    base,_=read_artifact(packet);ids,learned=decode(wire.read_bytes())
    shapes=[0]+[sum(1<<p for p in shape(t)) for t in itertools.product(range(31),range(31),range(2),range(2))]
    incident=[[] for _ in range(1089)]
    for i,s in enumerate(shapes):
        while s:
            b=s&-s;s^=b;incident[b.bit_length()-1].append(i)
    counter={}
    top=4933
    for q,cap in enumerate((2,5,5,2)):
        r=(q//2)*17;c=(q%2)*17
        for i in range(256):
            hole=hv(r+i//16,c+i%16);row=top+1+i*cap;cell=q*256+i
            counter[frozenset((-hole,row))]=(3,[cell])
            if i:
                for j in range(cap):counter[frozenset((-(row-cap+j),row+j))]=(4,[5*cell+j])
                for j in range(cap-1):counter[frozenset((-hole,-(row-cap+j),row+j+1))]=(5,[5*cell+j])
                counter[frozenset((-hole,-(row-1)))] = (6,[cell])
        top+=256*cap
    fixed={hv(2,3),hv(3,0),hv(30,29),hv(29,32)}
    prev={};tags=bytearray(varint(len(ids)));trees=bytearray();receipt=[]
    for source_id in ids:
        c=base[source_id-1]
        if any(abs(l)>4933 for l in c):
            k,args=counter[frozenset(c)]
        elif len(c)==1:
            lit=c[0];cell=abs(lit)-3845;r,col=divmod(cell,33)
            assert ((r==16 or col==16) and lit<0) or (((r<16 and col<16) or (r>16 and col>16)) and (lit>0)==(abs(lit) in fixed))
            k,args=7,[2*cell+(lit>0)]
        elif all(x<0 for x in c):
            a,b=sorted(-l for l in c);assert len(c)==2
            if b<=3844:
                assert shapes[a]&shapes[b]
                k,args=1,[a-1,b-a]
            else:
                assert (shapes[a]>>(b-3845))&1
                k,args=2,[a-1,b-3845]
        elif all(3845<=x<=4933 for x in c):
            cells=sorted(x-3845 for x in c);assert len(set(cells))==len(c)
            tokens,depth=cut_tree(cells,shapes,incident)
            k,args=8,[len(receipt)]
            trees.extend(varint(len(cells))+deltas(cells)+varint(len(tokens))+tokens)
            receipt.append(dict(source_id=source_id,cells=len(cells),nodes=len(tokens),depth=depth,preorder_sha256=digest(tokens)))
        else:
            hole,=[lit for lit in c if lit>=3845];cell=hole-3845
            assert set(c)==set(incident[cell])|{hole}
            k,args=0,[cell]
        tags.append(k)
        for j,x in enumerate(args):
            old=prev.get((k,j),0)
            tags.extend(varint(zig(x-old)))
            prev[k,j]=x
    tree_data=varint(len(receipt))+trees
    from measure import encode
    learned_only=encode([],learned)[1:]
    complete=varint(len(tags))+tags+varint(len(tree_data))+tree_data+learned_only
    target=out/"p00-physical.wire";target.write_bytes(complete)
    import base64
    report=dict(physical_inputs=len(ids),cut_trees=len(receipt),cut_nodes=sum(i['nodes'] for i in receipt),
          max_cut_depth=max(i['depth'] for i in receipt),tag_bytes=len(tags),tree_bytes=len(tree_data),
          learned_bytes=len(learned_only),wire_bytes=len(complete),base64_bytes=len(base64.b64encode(complete)),
          wire_sha256=digest(complete),cuts=receipt)
    (out/"physical.json").write_text(json.dumps(report,indent=2)+'\n')
    print({k:v for k,v in report.items() if k!='cuts'})
if __name__=='__main__':main()
