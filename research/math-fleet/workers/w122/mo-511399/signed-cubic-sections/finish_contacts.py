"""Resolve every remaining cubic contact and record the classification of all 888 choices."""
import json
from collections import Counter
from conic_sections import P,root
from rational_classification import cluster

def records(name):
    return [json.loads(line) for line in (root/name).read_text().splitlines()]
def key(row):
    return tuple(row['nodes']),tuple(row['signs'])
def run():
    base=records('hermite-divisor.jsonl');remaining=records('hermite-remaining.jsonl')
    table={key(row):row['proof'] for row in base}
    assert len(table)==len(base)==888 and sum(v is None for v in table.values())==len(remaining)==59
    for row in remaining:
        k=key(row);assert table[k] is None
        table[k]=row['proof']
    extras=[]
    for packet in records('hermite-cubics.jsonl'):
        for row in packet['rows']:
            k=tuple(packet['nodes']),tuple(row['signs'])
            if table[k].get('reason')=='open':
                H=list(map(P,row['H']))
                while not H[0]:H=H[1:]
                table[k]=cluster(H)
                extras.append(dict(nodes=k[0],signs=k[1],proof=table[k]))
    assert len(extras)==4
    (root/'hermite-clusters.jsonl').write_text(''.join(json.dumps(e,separators=(',',':'))+'\n' for e in extras))
    seen=Counter()
    for v in table.values():
        seen[v.get('method') or v['reason']]+=1
        assert not v.get('new_inputs') and all(hit[2] for hit in v.get('positive',[]))
        if 'sections' in v:
            assert all(s['reason'] in ('known','nonpositive') and not s.get('new_inputs') for s in v['sections'])
    assert sum(seen.values())==888 and 'open' not in seen
    result=dict(choices=len(table),methods=dict(seen),new_positive_square_inputs=[])
    print(result)
    (root/'hermite-complete.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
if __name__=='__main__':run()
