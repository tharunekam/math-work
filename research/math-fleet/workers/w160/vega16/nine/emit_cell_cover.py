"""Connect the 343 terminal Lean packet facts and the 153 exact midpoint splits."""
import json
from pathlib import Path
from emit_numeric_lean import packed

ROOT = Path(__file__).parent

def emit():
    energy = json.loads((ROOT / 'energy-certificate.json').read_text())
    router = json.loads((ROOT / 'router-certificate.json').read_text())
    nbank = len(energy['halves'])
    lines = ['import Mathlib', '', 'namespace W160AllCells',
             'open W160NinePacket W160NineMeaning W160CellCover', '',
             'private theorem chunk (k start size : ℕ)',
             '    (h : ((List.range size).all fun j => bankOK (start+j)) = true)',
             '    (hlo : start ≤ k) (hhi : k < start+size) : bankOK k = true := by',
             '  have hm : k-start ∈ List.range size := List.mem_range.mpr (by omega)',
             '  have hpos : start+(k-start) = k := by omega',
             '  simpa only [hpos] using List.all_eq_true.mp h _ hm', '',
             'theorem bank_valid (k : ℕ) (hk : k < bank.size) : bankOK k = true := by',
             f'  change k < {nbank} at hk']
    chunks = [(i, min(12, nbank-i)) for i in range(0, nbank, 12)]
    def add_chunk(chunks, depth, first):
        prefix = '  ' * depth + first
        if len(chunks) == 1:
            start, size = chunks[0]
            lines.append(prefix + f'exact chunk k {start} {size} bank_{start} (by omega) (by omega)')
        else:
            mid = len(chunks) // 2
            lines.append(prefix + f'by_cases h{depth} : k < {chunks[mid][0]}')
            add_chunk(chunks[:mid],depth+1,'· ')
            add_chunk(chunks[mid:],depth+1,'· ')
    add_chunk(chunks,0,'  ')
    lines += ['']
    leaf_id = internal_id = 0
    def visit(points,node):
        nonlocal leaf_id, internal_id
        if 'policies' in node:
            i = leaf_id
            leaf_id += 1
            return f'weights_{i}', f'(terminal _ _ bank_valid leaf_{i})'
        i, j = node['edge']
        midpoint = [(a+b)//2 for a,b in zip(points[i],points[j])]
        assert all(2*c == a+b for a,b,c in zip(points[i],points[j],midpoint))
        left, right = points.copy(), points.copy()
        left[j] = midpoint
        right[i] = midpoint
        lname, lp = visit(left,node['children'][0])
        rname, rp = visit(right,node['children'][1])
        k = internal_id
        internal_id += 1
        weights = '#['+', '.join(str(packed(v,9)) for v in points)+']'
        lines.extend([f'def cell_{k} : Array ℕ := {weights}',
            'set_option maxRecDepth 16000 in','set_option maxHeartbeats 4000000 in',
            f'theorem good_{k} : Good cell_{k} :=',
            f'  glue cell_{k} {lname} {rname} {j} {i} (by decide) (by decide +kernel)',
            f'    (by decide +kernel) {lp} {rp}', ''])
        return f'cell_{k}',f'good_{k}'
    for j,(simplex,cell) in enumerate(zip(router['simplices'],energy['cells'])):
        points = [[16*x for x in router['vertices_deci_thirds'][i]] for i in simplex]
        w,pf = visit(points,cell)
        lines.extend([f'abbrev simplex_{j} := {w}',f'theorem good_root_{j} : Good simplex_{j} := {pf}', ''])
    assert len(router['simplices']) == 190 and leaf_id == 343 and internal_id == 153
    lines.extend(['end W160AllCells',''])
    return '\n'.join(lines)

if __name__ == '__main__':
    (ROOT / 'AllCells.lean').write_text(emit())
