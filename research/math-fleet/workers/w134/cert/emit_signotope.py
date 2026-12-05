"""Compile a finite signotope LRAT into a self-contained kernel-replayed Lean proof."""
import argparse
from collections import Counter
import gzip
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import re


def read_proof(cnf_path, proof_path):
    inputs = []
    for line in cnf_path.read_text().splitlines():
        fields = line.split()
        if not fields or fields[0] in ('c', 'p'):
            continue
        row = list(map(int, fields))
        assert row[-1] == 0
        inputs.append(row[:-1])
    clauses = dict(enumerate(inputs, 1))
    antecedents = {}
    raw = proof_path.read_bytes()
    if raw.startswith(b'\x1f\x8b'):
        raw = gzip.decompress(raw)
    for line in raw.splitlines():
        fields = line.split()
        if not fields or fields[0] == b'c' or fields[1] == b'd':
            continue
        n, *parts = map(int, fields)
        j = parts.index(0)
        row, reasons = parts[:j], parts[j+1:-1]
        assert parts[-1] == 0 and n not in clauses and n > len(inputs)
        assert reasons and all(0 < k < n and k in clauses for k in reasons)
        clauses[n] = row
        antecedents[n] = reasons
        if not row:
            break
    else:
        raise ValueError('no empty clause')
    used = set()
    pending = [n]
    while pending:
        k = pending.pop()
        if k not in used:
            used.add(k)
            pending.extend(antecedents.get(k, []))
    order = sorted(used)
    initial = sum(k <= len(inputs) for k in order)
    indices = {k: i for i, k in enumerate(order)}
    variables = sorted({abs(v) for k in used for v in clauses[k]})
    dense = {v: i for i, v in enumerate(variables)}
    lit = [[2*dense[abs(v)] + (v > 0) for v in clauses[k]] for k in order]
    reason = []
    for k in order[initial:]:
        false = set(clauses[k])
        hints = []
        for j in antecedents[k]:
            available = [v for v in clauses[j] if v not in false]
            hints.append(indices[j])
            if not available:
                break
            if len(available) != 1:
                raise ValueError(f'non-unit antecedent {j} of {k}')
            false.add(-available[0])
        else:
            raise ValueError(f'no conflict at {k}')
        reason.append(hints)
    return variables, lit, reason, initial


def balanced(items, combine):
    if len(items) == 1:
        return items[0]
    j = len(items) // 2
    return combine(balanced(items[:j], combine), balanced(items[j:], combine))


def numeral(value):
    a, b = str(value), hex(value)
    return a if len(a) <= len(b) else b


def array(name, values):
    return f'def {name} : Array Nat := #[' + ','.join(map(numeral, values)) + ']\n'


def table(name, rows, a, b):
    w = max(1, max((max(row, default=0) for row in rows)).bit_length())
    common, occasional, stream = [], [], []
    for start in range(0, len(rows), 256):
        block = rows[start:start+256]
        counts = Counter(v for row in block for v in row)
        ranked = sorted(counts, key=lambda v: (-counts[v], v))
        first, second = ranked[:1<<a], ranked[1<<a:(1<<a)+(1<<b)]
        common.append(sum(v << (i*w) for i, v in enumerate(first)))
        occasional.append(sum(v << (i*w) for i, v in enumerate(second)))
        codes = {v: (i<<1, a+1) for i, v in enumerate(first)}
        codes.update({v: (i<<2|1, b+2) for i, v in enumerate(second)})
        for row in block:
            x = 1
            for v in reversed(row):
                c, k = codes.get(v, (v<<2|3, w+2))
                x = x<<k | c
            stream.append(x)
    out = []
    pages = []
    for i in range(0, len(rows), 64):
        s = f'{name}{i//64}'
        out.append(array(s, stream[i:i+64]))
        pages.append((i,s))
    def split(p,q):
        return (p[0],f'(if i < {q[0]} then {p[1]} else {q[1]})')
    out.append(f'def {name}Read (i : Nat) := ({balanced(pages,split)[1]}).getD (i % 64) 0\n')
    out += [array(name+'A', common), array(name+'B', occasional)]
    out.append(f'''def {name}Decode (p q : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => if x ≤ 1 then [] else
    if x % 2 = 0 then ((p >>> ({w} * ((x >>> 1) % {1<<a}))) % {1<<w}) :: {name}Decode p q n (x >>> {a+1})
    else if x % 4 = 1 then ((q >>> ({w} * ((x >>> 2) % {1<<b}))) % {1<<w}) :: {name}Decode p q n (x >>> {b+2})
    else ((x >>> 2) % {1<<w}) :: {name}Decode p q n (x >>> {w+2})
def {name}List (i : Nat) := {name}Decode ({name}A.getD (i / 256) 0) ({name}B.getD (i / 256) 0) {max(map(len,rows))} ({name}Read i)
''')
    return ''.join(out)


def chunks(name, kind, check, join, start, stop, size):
    lines, names = [], []
    for i in range(start, stop, size):
        j = min(stop, i+size)
        lines.append(f'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ndef {name}{i} : PLift ({kind} {i} {j}) := ⟨{check} (n := {j-i}) (by decide +kernel)⟩\n')
        names.append(f'{name}{i}.down')
    return ''.join(lines), balanced(names, lambda x,y: f'({join} {x} {y})')


def compile_proof(src, variables, lits, reasons, initial, case):
    tail = src.index('def db (i : Nat)')
    k = src.index('set_option maxRecDepth',src.index('theorem joinSlices',tail))
    g = src.index('end W93Proof',k)
    s = src.index('set_option maxRecDepth',src.index('end W93Geom', g))
    f = src.index('theorem finiteOutcome',s)
    proof_rows, joined = chunks('slice','Slice','sliceOfCheck','joinSlices',initial,len(lits),32)
    geometric_rows, geometry = chunks('source','SourceSlice','sourceChecked','sourceJoin',0,initial,80)
    prefix = src[:src.index('def lit0 :')].replace('Finite H3',f'Finite H{case}')
    template = src[tail:k].replace('4908',str(initial))
    last = len(lits)-1
    unsat = f'''theorem unsat (p : Nat → Prop) (hop : ∀ l, p l → ¬ p (opp l)) (inputs : ∀ j, j < {initial} → W93Rup.Satisfied p (db j)) : False := by
  have hx := W93Rup.replay (last := {last}) hop inputs (fun i lo hi => {joined} i lo (by omega)) {last} (by decide)
  have he : db {last} = [] := by decide +kernel
  rw [he] at hx
  obtain ⟨i,hi,_⟩ := hx; simp at hi
'''
    codes = [256*a+16*b+c for a,b,c in combinations(range(16),3)]
    codes.extend(4096+256*t+16*a+b for t in range(1,5) for a,b in combinations(range(16),2))
    geom, n = re.subn(r'^def physical : Array Nat := #\[.*\]$',lambda _: array('physical',[codes[v-1] for v in variables]).rstrip(),src[g:s],flags=re.M)
    assert n == 1
    u, v = ('true' if case <= 2 else 'false'), ('true' if case % 2 else 'false')
    geom = geom.replace('((10,11,12),false),((7,9,10),true)',f'((10,11,12),{u}),((7,9,10),{v})')
    bridge, n = re.subn(r'^  exact fun i hi => sourceSound .*$',lambda _: f'  exact fun i hi => sourceSound hp hn hu ({geometry} i (Nat.zero_le i) hi)',src[f:],flags=re.M)
    assert n == 1 and bridge.count('R1_H1_R1.H3 := by') == 2
    bridge = bridge.replace('semanticToH3',f'semanticToH{case}').replace('R1_H1_R1.H3 := by',f'R1_H1_R1.H{case} := by').replace('canonical H3 reduction','canonical reduction')
    bridge = bridge.replace('g 10 11 12 = false → g 7 9 10 = true',f'g 10 11 12 = {u} → g 7 9 10 = {v}')
    lt = min((table('lit',lits,a,b) for a,b in [(4,5),(5,5),(5,6),(6,6)]),key=len)
    rt = min((table('reason',reasons,a,b) for a,b in [(5,6),(6,6),(6,7),(7,7),(7,8),(8,7)]),key=len)
    return prefix+lt+rt+template+proof_rows+unsat+geom+geometric_rows+bridge


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('template','cnf','lrat','output'):
        parser.add_argument(name,type=Path)
    parser.add_argument('--case',type=int,choices=range(1,5),required=True)
    args = parser.parse_args()
    data = read_proof(args.cnf,args.lrat)
    generated = compile_proof(args.template.read_text(),*data,args.case)
    args.output.write_text(generated)
    print(f'{len(data[0])} variables, {data[3]} source clauses, {len(data[2])} learned clauses, {sum(map(len,data[2]))} propagations, {len(generated.encode())} bytes, sha256 {sha256(generated.encode()).hexdigest()}')
