"""Assemble the compact representative proof and its independently checkable row literals."""
import argparse
from hashlib import sha256
from pathlib import Path
import json
from make_cover import all_paths, bits, extend, packed
from replay_quotient import replay


def build(packet):
    receipt = replay(packet)
    assert receipt['max_order'] == 20
    nodes = json.loads(packet.read_text())['nodes']
    order = sorted(range(len(nodes)), key=lambda i: -sum(x.bit_count() for x in nodes[i]['rows']))
    rank = {old: new for new, old in enumerate(order)}
    database = []
    for nid in order:
        node = nodes[nid]
        g = node['rows']
        i = node['pivot']
        k = len(g)
        known = g[i]
        degree = known.bit_count()
        free = sum(1 << j for j, row in enumerate(g) if row.bit_count() < 4)
        candidates = [j for j in bits(free & ~known & ~(1 << i))]
        walks = all_paths(g, i)
        blocks = [walks[j] for j in candidates if j in walks]
        if node['shortage']:
            need = max(0, len(candidates) + 20 - k - (4-degree) + 1)
            blocks = sorted(blocks, key=lambda p:(len(p),p))[:need]
        transitions = []
        for entry in node['extensions']:
            old, dest = entry[:2]
            mask = known | sum(1 << v for v in old)
            ext, witness = extend(g, i, old, 4-mask.bit_count())
            perm = 0
            if dest is None:
                assert witness
                action = 2*packed(witness) + 1
            else:
                assert not witness and rank[dest] < rank[nid]
                action = 2*rank[dest]
                if entry[2] is not None and entry[2] != list(range(len(ext))):
                    perm = sum(v << (5*j) for j, v in enumerate(entry[2]))
            transitions.append((mask,action,perm))
        edges=[(u,v) for u,r in enumerate(g) for v in bits(r) if u<v]
        database.append((k,edges,i,[packed(p) for p in blocks],transitions))
    return rank[0], database


def literal(value):
    if isinstance(value, int):
        return str(value)
    left,right = ('[',']') if isinstance(value,list) else ('(',')')
    return left + ','.join(map(literal,value)) + right


def render(packet, source, receipt, *, prepared=None):
    root = Path(__file__).resolve().parents[1]
    rootid, database = build(packet) if prepared is None else prepared
    parts = ['import OMAReductions.R_Erdos64_erdos_64_R4_H1_R1_H1_R1\nimport Mathlib',
        '/-!\n# Eight-cycles in square-free four-regular graphs of order at most twenty\n\n'
        'Start from one named vertex and saturate a chosen vertex in each partial graph. '
        'List all feasible sets of already named neighbors and then name its remaining '
        'neighbors consecutively. Distinct paths witness forbidden squares and eight-cycles. '
        'Each surviving extension embeds an earlier, independently verified representative.\n-/']
    for m in ['NewNeighbors','PathExclusion','ExactGrowth','Capacity','Transition','Cover','CheckTree',
              'Relabel','QuotientCheck']:
        src=(root/'lean'/f'{m}.lean').read_text()
        if m=='CheckTree':
            # Only shared path decoder and concrete cycle test are needed in this variant.
            src=src[:src.index('def lookupAction')].rstrip()+'\n\nend W141\n'
        parts.append('\n'.join(l for l in src.splitlines() if not l.startswith('import ')).strip())
    parts.append('namespace W141\n')
    for i,row in enumerate(database):
        parts.append(f'private def cardRow{i} : QuotientRow :=\n  ⟨' + ', '.join(literal(v) for v in row) + '⟩')
    parts.append('private def representatives : Array QuotientRow := #[\n' + ', '.join(
        f'cardRow{i}' for i in range(len(database)))+'\n]')
    parts.append('private def representative (i : ℕ) := representatives.getD i default')
    good=[]
    for i in range(len(database)):
        good.append(f'checkedRow{i}')
        parts.append(f'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'
                      f'private theorem checkedRow{i} : quotientOK representative {i} = true := by decide +kernel')
    parts.append(f'private theorem checkedRows (i : Fin {len(database)}) : quotientOK representative i = true := by\n'
                 '  fin_cases i\n' + '\n'.join('  · exact '+t for t in good))
    parts.append(f'theorem finiteCase : OMA.R_Erdos64_erdos_64_R4_H1_R1_H1_R1.H1 :=\n'
                 f'  completeOfQuotient representative {len(database)} {rootid} (by decide) rfl rfl checkedRows\n\nend W141')
    parts.append('theorem OMA.solution : OMA.R_Erdos64_erdos_64_R4_H1_R1_H1_R1.H1 := W141.finiteCase')
    result='\n\n'.join(parts)+'\n'
    source.parent.mkdir(exist_ok=True,parents=True)
    source.write_text(result)
    receipt.write_text(json.dumps({'certificate_sha256':sha256(packet.read_bytes()).hexdigest(),
        'source_sha256':sha256(result.encode()).hexdigest(),'source_bytes':len(result.encode()),
        'root_index':rootid, 'database':database, 'official_lean':'pending'},separators=(',',':'))+'\n')
    print(source, len(result.encode()), 'bytes,',len(database),'rows')


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ['certificate','source','receipt']:
        p.add_argument(arg,type=Path)
    args=p.parse_args()
    render(args.certificate,args.source,args.receipt)
