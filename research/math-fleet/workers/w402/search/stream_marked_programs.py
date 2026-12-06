"""Encode complete marked growth trees in depth-first order and replay all original child addresses."""
import argparse,collections,hashlib,inspect,json
from pathlib import Path
import sys

def main():
    cli=argparse.ArgumentParser()
    cli.add_argument('worker',type=Path);cli.add_argument('distance',type=int);cli.add_argument('copies',type=Path);cli.add_argument('output',type=Path)
    args=cli.parse_args();worker=args.worker.resolve();sys.path.insert(0,str(worker/'search'))
    from check_growth_physical import inputs,replay
    from geodesic_surplus import packed_rows
    source,plan=inputs(worker,args.distance)
    copy=json.loads(args.copies.read_bytes());assert copy['source_sha256']==hashlib.sha256(source.encode()).hexdigest()
    retained={tuple(r[:2]) for r in copy['retained_roots']};trees={};opcodes=collections.Counter()
    body=inspect.getsource(replay);token='x, y = node.fields % 32, (node.fields >> 5) % 32'
    assert body.count(token)==1 and body.count('def extend(v, child):')==1
    body=body.replace(token,token+'\n        trees.setdefault(origin,[]).append([tag,x,y,[]])\n        here=trees[origin][-1]')
    body=body.replace('def extend(v, child):', 'def extend(v, child):\n            here[3].append((v,len(trees[origin])))')
    scope=dict(replay.__globals__,trees=trees);exec(body,scope)
    stats=scope['replay'](args.distance,source,plan,packed_rows(source))
    def subtree(nodes,i):
        tag,x,y,children=nodes[i];prefix=bytes([8*x+tag])
        if tag in (0,3):prefix+=bytes([y])
        if tag in (0,2):assert not children;return prefix
        blocks=[subtree(nodes,k) for _,k in children]
        if tag in (3,4):
            assert len(children)==1
            return prefix+blocks[0]
        assert tag in (5,6)
        offsets=[];relative=0
        for (v,_),block in zip(children,blocks):
            offsets.append((v,relative));relative+=len(block)
        width=1 if not offsets or offsets[-1][1]<256 else 2
        if len(children)>21:raise ValueError('branch fanout')
        tables=bytes([len(children)+(32 if width==2 else 0)])+b''.join(bytes([v])+off.to_bytes(width,'little') for v,off in offsets)
        return prefix+tables+b''.join(blocks)
    def decode(raw,ptr):
        head=raw[ptr];tag=head&7;x=head>>3;y=0;ptr+=1
        if tag in (0,3):y=raw[ptr];ptr+=1
        if tag in (0,2):children=[]
        elif tag in (3,4):children=[(None,ptr)]
        elif tag in (5,6):
            control=raw[ptr];ptr+=1;width=1+(control>>5);length=control&31
            start=ptr+(width+1)*length
            children=[(raw[ptr+(width+1)*i],start+int.from_bytes(raw[ptr+(width+1)*i+1:ptr+(width+1)*(i+1)],'little')) for i in range(length)]
        else:raise ValueError('bad tag')
        return tag,x,y,children
    def audit(nodes,i,raw,addr,visited):
        if addr in visited:raise ValueError('cyclic or reused record')
        visited.add(addr)
        expect=nodes[i];tag,x,y,children=decode(raw,addr)
        assert (tag,x)==tuple(expect[:2]) and (tag not in (0,3) or y==expect[2]) and len(children)==len(expect[3])
        for (v,offset),(actual,j) in zip(children,expect[3]):
            if v is not None and v!=actual:raise ValueError('wrong branch label')
            audit(nodes,j,raw,offset,visited)
    raw=bytearray([7]);addresses=[]
    for key in sorted(retained):
        nodes=trees[key];start=len(raw);encoded=subtree(nodes,0);raw.extend(encoded);visited=set();audit(nodes,0,raw,start,visited)
        assert len(visited)==len(nodes);addresses.append([*key,start,len(encoded),len(nodes)])
        opcodes.update(t[0] for t in nodes)
    assert sum(opcodes.values())==copy['retained_visits']
    out=args.output;out.mkdir(parents=True,exist_ok=True);(out/'program.bin').write_bytes(raw)
    receipt={'distance':args.distance,'source_sha256':copy['source_sha256'],'all_visits':stats['states'],'retained_roots':len(retained),'retained_visits':sum(opcodes.values()),'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'opcodes':dict(sorted(opcodes.items())),'roots':addresses}
    (out/'program.json').write_text(json.dumps(receipt,separators=(',',':'))+'\n')
    print(json.dumps({k:v for k,v in receipt.items() if k!='roots'}))
if __name__=='__main__':main()
