"""Assemble the smaller proof using explicit embeddings of proper subgraphs."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from assemble_quotient import build, render
from audit_quotient_source import verify


def prepare(packet, cover_path):
    _, earlier = build(packet)
    graphs = json.loads(packet.read_text())['nodes']
    cover = {int(k):{int(j):v for j,v in children.items()}
             for k,children in json.loads(cover_path.read_text()).items()}
    original_order = sorted(range(len(graphs)),key=lambda i:-sum(x.bit_count() for x in graphs[i]['rows']))
    original_rank = {r:i for i,r in enumerate(original_order)}
    order,visiting,finished=[],set(),set()
    def visit(r):
        if r in visiting: raise ValueError('cyclic row reference')
        if r in finished: return
        visiting.add(r)
        for item in cover[r].values(): visit(item['row'])
        visiting.remove(r); finished.add(r); order.append(r)
    visit(0)
    if finished!=set(cover):raise ValueError('unreachable rows')
    rank={p:i for i,p in enumerate(order)}
    out=[]
    for p in order:
        k,edges,pivot,blocks,actions=earlier[original_rank[p]]
        revised=[]
        for key,act,map_code in actions:
            if act%2:
                revised.append((key,act,map_code))
                continue
            dest=original_order[act//2]
            witness=cover[p][dest]
            child=witness['row']
            pattern_to_dest=witness['map']
            dest_order=len(graphs[dest]['rows'])
            dest_to_ext=[(map_code>>(5*j))&31 for j in range(dest_order)] if map_code else list(range(dest_order))
            names=[dest_to_ext[v] for v in pattern_to_dest]
            composed=0 if names==list(range(len(names))) else sum(v<<(5*j) for j,v in enumerate(names))
            assert rank[child]<rank[p]
            revised.append((key,2*rank[child],composed))
        out.append([k,edges,pivot,blocks,revised])
    return rank[0],out


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ['certificate','cover','source','receipt']:
        p.add_argument(arg,type=Path)
    a=p.parse_args()
    db=prepare(a.certificate,a.cover)
    render(a.cover,a.source,a.receipt,prepared=db)
    result=verify(a.source)
    result.update(source_certificate_sha256=sha256(a.certificate.read_bytes()).hexdigest(),
                  cover_sha256=sha256(a.cover.read_bytes()).hexdigest())
    a.receipt.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result))
