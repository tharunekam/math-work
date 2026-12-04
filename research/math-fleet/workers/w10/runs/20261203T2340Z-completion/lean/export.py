"""Write one OMA proof only from a checked unrestricted LRAT or a counterexample packing."""
import argparse
import hashlib
import json
import gzip
import lzma
import tempfile
import zlib
from pathlib import Path

HERE = Path(__file__).resolve().parent
CNF_HASH = '23768599ae410a49433aa27ec2ef1a209e85993aadea2a1f54f5dd8b3905b225'
CAP = 524288
HEARTBEATS = 'set_option maxRecDepth 65536 in\nset_option maxHeartbeats 50000000 in\n'


def require(test, message):
    if not test:
        raise ValueError(message)


def encode_tag(kind, first, second=0):
    require(0 <= kind < 7 and 0 <= first < 8192 and 0 <= second < 8192, 'invalid primitive')
    return kind + 8*first + 65536*second


def tile_points(k, n=35):
    r, c = divmod(k//4, n-2)
    a, b = divmod(k%4, 2)
    return {(r+2*a, c+j) for j in range(3)} | {(r+j, c+2*b) for j in range(3)}


def decode_input(row):
    x, *tail = row
    y = tail[0] if tail else 0
    if x > 0:
        p = row[-1] - 4357
        require(0 <= p < 1225 and all(v > 0 for v in row), 'malformed coverage clause')
        return encode_tag(0, p)
    if -x <= 4356:
        require(len(row) == 2 and y < 0, 'malformed tile conflict')
        t = -x-1
        if -y <= 4356:
            s = -y-1
            require(s != t and tile_points(s) & tile_points(t), 'nonphysical conflict')
            return encode_tag(1, t, s)
        p = -y-4357
        require(0 <= p < 1225 and divmod(p, 35) in tile_points(t), 'invalid tile/hole conflict')
        return encode_tag(2, t, p)
    if -x <= 5581:
        p = -x-4357
        if y > 0:
            require(len(row) == 2 and y == 5582+15*p, 'bad counter seed')
            return encode_tag(3, p)
        require(p > 0, 'invalid predecessor row')
        if len(row) == 2:
            require(y == -(5582+15*(p-1)+14), 'bad overflow')
            return encode_tag(6, p-1)
        j = -y-5582-15*(p-1)
        require(len(row) == 3 and 0 <= j < 14 and row[2] == 5582+15*p+j+1, 'bad counter step')
        return encode_tag(5, p-1, j)
    p, j = divmod(-x-5582, 15)
    require(0 <= p < 1224 and len(row) == 2 and y == -x+15, 'bad counter carry')
    return encode_tag(4, p, j)


def load_cnf(path):
    require(hashlib.sha256(path.read_bytes()).hexdigest() == CNF_HASH, 'unrecognized baseline SHA-256')
    with path.open() as f:
        require(next(f).split() == ['p', 'cnf', '23956', '255372'], 'unexpected DIMACS header')
        rows = {}
        for i, line in enumerate(f, 1):
            vals = list(map(int, line.split()))
            require(vals[-1] == 0 and 0 not in vals[:-1], 'malformed DIMACS')
            rows[i] = tuple(vals[:-1])
    require(len(rows) == 255372, 'incomplete DIMACS')
    return rows


def reverse_lines(path):
    """Read ordinary ASCII backwards, or locally re-block a compressed source first."""
    block_size = 2**20
    if path.suffix in ('.gz','.xz'):
        opener = gzip.open if path.suffix == '.gz' else lzma.open
        with opener(path, 'rb') as source, tempfile.TemporaryFile(dir=HERE) as spool:
            ends = [0]
            while chunk := source.read(block_size):
                chunk += source.readline()
                spool.write(zlib.compress(chunk, 2))
                ends.append(spool.tell())
            for hi, lo in zip(reversed(ends[1:]), reversed(ends[:-1])):
                spool.seek(lo)
                yield from reversed(zlib.decompress(spool.read(hi-lo)).splitlines())
        return
    with path.open('rb') as f:
        end = f.seek(0, 2)
        suffix = b''
        while end:
            lo = max(0, end-block_size)
            f.seek(lo)
            parts = (f.read(end-lo)+suffix).split(b'\n')
            suffix = parts[0]
            yield from reversed(parts[1:])
            end = lo
        if suffix:
            yield suffix


def load_lrat(path, initial_count, goals=None):
    needed = set(goals or ())
    terminal = max(needed, default=None)
    steps = {}
    previous = None
    for line in reverse_lines(path):
        fields = line.split()
        if not fields or fields[0] == b'c' or (len(fields) >= 2 and fields[1] == b'd'):
            continue
        i = int(fields[0])
        require(i > initial_count and (previous is None or i < previous), 'out-of-order addition')
        previous = i
        if terminal is None and len(fields) >= 3 and fields[1] == b'0':
            terminal = i
            needed.add(i)
        if i not in needed:
            continue
        vals = list(map(int, fields))
        require(vals[-1] == 0, f'unterminated LRAT addition {i}')
        cut = vals.index(0, 1)
        clause, hints = vals[1:cut], vals[cut+1:-1]
        require(all(0 < j < i for j in hints), f'non-RUP or invalid antecedent at reachable addition {i}')
        needed.remove(i)
        needed.update(j for j in hints if j > initial_count)
        steps[i] = (tuple(clause),tuple(hints))
        if not needed:
            break
    require(terminal is not None, 'LRAT has no empty derived clause')
    require(not needed, 'incomplete LRAT dependency graph')
    return steps, terminal

def verify_rup(clause, hints, db):
    denied = set(clause)
    for i in hints:
        free = [l for l in db[i] if l not in denied]
        if not free:
            return True
        if len(free) != 1:
            return False
        denied.add(-free[0])
    return False


def slice_steps(init, steps, goals, extra=None):
    extra = extra or {}
    pending = list(goals)
    needed = set()
    while pending:
        i = pending.pop()
        if i in needed:
            continue
        needed.add(i)
        if i not in init:
            require(i in steps, f'missing referenced clause {i}')
            _, hints = steps[i]
            require(all(j > 0 for j in hints), f'reachable RAT step {i} requires a RAT checker')
            pending.extend(hints)
    renumber = {}
    tags = {}
    inputs = []
    db = []
    for i in sorted(needed & init.keys()):
        tag = extra[i] if i in extra else decode_input(init[i])
        if tag not in tags:
            tags[tag] = len(inputs)
            inputs.append(tag)
            db.append(init[i])
        renumber[i] = tags[tag]
    clauses, traces = [], []
    for i in sorted(needed & steps.keys()):
        clause, hints = steps[i]
        require(all(l != 0 for l in clause), 'zero in derived literal list')
        dense_hints = [renumber[h] for h in hints]
        idx = len(db)
        renumber[i] = idx
        require(verify_rup(clause, dense_hints, db), f'RUP replay failed at LRAT step {i}')
        clauses.append(pack_clause(clause))
        traces.append(pack_hints(dense_hints, idx))
        db.append(clause)
    return inputs, clauses, traces


def pack_fields(vals):
    require(len(vals) < 65536, 'row exceeds 16-bit count')
    bits = len(vals)
    pos = 16
    for v in vals:
        require(0 <= v < 1 << 24, 'wire integer exceeds 24 bits')
        while v >= 8:
            bits |= ((v%8)+8) << pos
            pos += 4
            v //= 8
        bits |= v << pos
        pos += 4
    return bits


def pack_clause(clause):
    prev = 0
    ds = []
    for a in sorted(2*abs(x)+(x > 0) for x in clause):
        ds.append(a-prev)
        prev = a
    return pack_fields(ds)


def pack_hints(hints, idx):
    ds = []
    for a in hints:
        diff = a-idx
        ds.append(2*diff if diff >= 0 else -2*diff-1)
        idx = a
    return pack_fields(ds)


def numeral(v):
    return str(v) if v < 1000 else hex(v)


def leaf(rows):
    width = max(x.bit_length() for x in rows)
    data = sum(x << (width*i) for i, x in enumerate(rows))
    uniform = f'(.page {width} {numeral(data)})'
    ends = [0]
    data = 0
    for x in rows:
        data |= x << ends[-1]
        ends.append(ends[-1] + x.bit_length())
    w = max(1, ends[-1].bit_length())
    offsets = sum(x << (w*i) for i, x in enumerate(ends))
    packed = f'(.packed {w} {numeral(offsets)} {numeral(data)})'
    return min((uniform, packed), key=len)


def table(name, values, start=0):
    pages = {}
    for i, value in enumerate(values, start):
        if value:
            pages.setdefault(i//8, [0]*8)[i%8] = value
    depth_needed = ((start+len(values)-1)//8).bit_length()
    defs = []
    counts = {}
    def tree(nodes, depth):
        if not nodes:
            return '(.page 0 0)'
        if depth == depth_needed:
            return leaf(nodes[0])
        branches = [{}, {}]
        for k, val in nodes.items():
            branches[k%2][k//2] = val
        left, right = (tree(b, depth+1) for b in branches)
        src = f'(.fork {left} {right})'
        if depth > 0 and depth%5 == 0:
            seq = counts.get(depth, 0)
            counts[depth] = seq+1
            sub = f'{name}d{depth}p{seq}'
            defs.append(f'private def {sub} : Table := {src}\n')
            return sub
        return src
    root = tree(pages, 0)
    defs.append(f'private def {name} : Table := {root}\n')
    return '\n'.join(defs)


def checks(m, n, chunk=16):
    result = []
    pred = 'validStep denseDb proofHints'
    def build(lo, hi):
        name = f'range{lo}to{hi}'
        if hi-lo <= chunk:
            method = 'by decide +kernel'
        else:
            mid = (lo+hi)//2
            left, right = build(lo, mid), build(mid, hi)
            method = f'by\n  exact scan_append (k:={mid-lo}) (l:={hi-mid}) {left} {right}'
        result.append(f'{HEARTBEATS}private theorem {name} : scan ({pred}) {lo} {hi-lo} = true := {method}\n')
        return name
    root = build(m, m+n)
    return '\n'.join(result), root


def build_rup(init, steps, goals, control=False, extra=None):
    tags, clauses, hints = slice_steps(init, steps, goals, extra)
    m, n = len(tags), len(clauses)
    require(n > 0, 'empty proof')
    src = (HERE/'Integration.lean').read_text().split('namespace Packing35\n\nopen OMA.S_oeis_a214294\n\ndef witnessShape')[0]
    cut_ids = [n//8 for n in tags if n%8 == 7]
    if cut_ids:
        from local_trees import files
        for module in ('LocalCuts.lean','RuleBridge.lean'):
            src += (HERE/module).read_text().split('\n',1)[1]
        defs, examples, records = files()
        src += '\nnamespace Packing35.Rup\n'
        for i in sorted(set(j//4 for j in cut_ids)):
            src += defs[i]+'\n'
        for j in cut_ids:
            src += examples[j]+'\n'
        src += '\nprivate def physicalInput (n : Nat) : PhysicalRule :=\n  if n%8=7 then\n    match n/8 with\n'
        for j in cut_ids:
            i, mode = divmod(j, 4)
            fuel = records[i]['fuel']
            src += f'    | {j} => cutRule {mode} (mask{i}.map (cornerPoint {mode})) tree{i} {fuel} 0 hit{i}m{mode}\n'
        src += '    | _ => tagRule 0\n  else tagRule n\n'
    else:
        src += '\nnamespace Packing35.Rup\n'
    src += table('inputCodes', tags)
    src += table('learned', clauses)
    src += table('proofHints', hints, m)
    if cut_ids:
        src += f'\nprivate def denseTags (i : Nat) := physicalInput (inputCodes.get i)\nprivate def denseDb := ruleDatabase denseTags {m} learned\n'
    else:
        src += f'\nprivate def denseTags (i : Nat) := checkedTag (inputCodes.get i)\nprivate def denseDb := database denseTags {m} learned\n'
    fragments, proof = checks(m, n)
    src += fragments
    if not control:
        require(not steps[goals[-1]][0], 'terminal clause is nonempty')
        src += f'\nprivate theorem refuted : ¬ (type_of% @OMA.S_oeis_a214294.main) := by\n'
        if cut_ids:
            src += f'  exact disproof_of_rules denseTags {m} {n} learned proofHints {proof} (by decide +kernel) (by decide)\n'
        else:
            src += f'  exact disproof_of_checked_trace denseTags {m} {n} learned proofHints (fun i _ => checkedTag_valid _) {proof} (by decide +kernel) (by decide)\n'
    src += '\nend Packing35.Rup\n'
    if not control:
        src += '\ntheorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a214294.main) := Packing35.Rup.refuted\n'
    return src, {'input_tags':m, 'retained_steps':n, 'source_bytes':len(src.encode()), 'root': not control}


def build_witness(path):
    raw = json.loads(path.read_text())
    n, tiles = raw['n'], raw['tiles']
    require(isinstance(n, int) and n >= 17, 'board below conjecture range')
    occupied, ks = set(), []
    for r,c,a,b in tiles:
        require(all(isinstance(x,int) for x in (r,c,a,b)), 'nonnumeric tile')
        require(0 <= r <= n-3 and 0 <= c <= n-3 and a in (0,1) and b in (0,1), 'tile off the board or invalid orientation')
        k = ((r*(n-2)+c)*2+a)*2+b
        pts = tile_points(k, n)
        require(occupied.isdisjoint(pts), 'overlap')
        occupied |= pts
        ks.append(k)
    require(len(ks) > (n*n-12)//5, 'witness does not exceed conjectured maximum')
    base = (HERE/'Integration.lean').read_text()
    src = base[:base.index('end Packing35')+len('end Packing35')]+'\n'+(HERE/'Witness.lean').read_text()
    src += '\nprivate def chosen : List Nat := [' + ','.join(map(str, sorted(ks))) + ']\n'
    src += f'\n{HEARTBEATS}theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a214294.main) := by\n  apply Packing35.disproof_of_witness (n:={n}) (by decide) chosen <;> decide +kernel\n'
    return src, {'n':n, 'tiles':len(tiles), 'source_bytes':len(src.encode()), 'root':True}


def add_corner_inputs(init):
    masks = json.loads((HERE.parent/'packing-computation/local-hole-cuts.json').read_text())
    table = {}
    for mode in range(4):
        for i,cells in enumerate(masks):
            holes = sorted(4357+35*(34-r if mode//2 else r)+(34-c if mode%2 else c) for r,c in cells)
            clause_id = len(init)+1
            init[clause_id] = tuple(holes)
            table[clause_id] = 7+8*(4*i+mode)
    return table


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    sub = ap.add_subparsers(dest='mode', required=True)
    for mode in ('rup','control'):
        arg = sub.add_parser(mode)
        arg.add_argument('cnf', type=Path)
        if mode == 'rup':
            arg.add_argument('lrat', type=Path)
        arg.add_argument('out', type=Path)
        arg.add_argument('--strengthened', action='store_true', help='accept the verified four-corner strengthening as extra inputs')
    arg = sub.add_parser('witness')
    arg.add_argument('witness', type=Path)
    arg.add_argument('out', type=Path)
    args = ap.parse_args()
    if args.mode == 'witness':
        src, stats = build_witness(args.witness)
    else:
        init = load_cnf(args.cnf)
        extra = add_corner_inputs(init) if args.strengthened else {}
        if args.mode == 'rup':
            steps, goal = load_lrat(args.lrat, len(init))
            src, stats = build_rup(init, steps, [goal], extra=extra)
        else:
            first = {}
            for i, c in init.items():
                first.setdefault(7 if i in extra else decode_input(c)%8, i)
            require(set(first)==set(range(8 if extra else 7)), 'missing input kind')
            steps = {len(init)+1+j:(init[i], (i,)) for j,i in enumerate(first.values())}
            src, stats = build_rup(init, steps, sorted(steps), control=True, extra=extra)
    print(json.dumps(stats, indent=2))
    require(stats['source_bytes'] <= CAP, 'exceeds 512-KiB source cap')
    args.out.write_text(src)


if __name__ == '__main__':
    main()
