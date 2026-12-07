"""Verify the sharp sparse-end upper bound and both attaining boards with the ordinary Lean kernel."""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import tarfile
import time

import check_dense_windows as common

root = Path(__file__).resolve().parent
build, lean = common.build, common.lean
source = root / 'sparse-end'
out = build / 'sparse-end'
out.mkdir(parents=True, exist_ok=True)
allowed = {'propext', 'Quot.sound', 'Classical.choice'}

def import_probe(name):
    args = [str(lean), '-j1', '--stdin']
    test = subprocess.run(args, input='import '+name+'\n', cwd=out,
        env=os.environ | {'LEAN_PATH': os.pathsep.join(map(str,(out,build)))},
        encoding='utf-8', stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=1800)
    return dict(command=args, stdin='import '+name+'\n', exit_status=test.returncode, stdout=test.stdout)

def compile_module(name, text):
    path = out / (name + '.lean')
    digest = hashlib.sha256(text.encode('utf-8')).hexdigest()
    receipt = out / (name + '.receipt.json')
    obj = out / (name + '.olean')
    if receipt.is_file() and obj.is_file() and path.is_file():
        old = json.loads(receipt.read_bytes())
        log_path = out / (name + '.log')
        if (old.get('clean') and old['exit_status'] == 0 and old['compiler'] == common.version
                and old['sha256'] == digest == hashlib.sha256(path.read_bytes()).hexdigest()
                and log_path.read_text(encoding='utf-8') == old['stdout']
                and obj.stat().st_size > 0 and (not old.get('olean_sha256')
                or hashlib.sha256(obj.read_bytes()).hexdigest() == old['olean_sha256'])):
            if old.get('import_check', {}).get('exit_status') == 0:
                return
            donor, native_receipt = build/(name+'.olean'), build/(name+'.local-receipt.json')
            if common.args.prepared and native_receipt.is_file() and donor.is_file():
                original = json.loads(native_receipt.read_bytes())
                if (original['exit'] == 0 and original['source_sha256'] == digest
                        and original['output'] == old['stdout'] and donor.read_bytes() == obj.read_bytes()):
                    old['independent_object_sha256'] = hashlib.sha256(obj.read_bytes()).hexdigest()
                    receipt.write_text(json.dumps(old, indent=2)+'\n', encoding='utf-8')
                    return
            probe = import_probe(name)
            if probe['exit_status'] == 0 and not probe['stdout'].strip():
                old.update(import_check=probe, olean_sha256=hashlib.sha256(obj.read_bytes()).hexdigest())
                receipt.write_text(json.dumps(old, indent=2)+'\n', encoding='utf-8')
                return
    for _ in range(180):
        if shutil.disk_usage(out).free >= 8*1024*1024:
            break
        time.sleep(5)
    pending = out / (name + '.lean.pending')
    pending.write_text(text, encoding='utf-8', newline='\n')
    pending.replace(path)
    args = [str(lean), '-j1', '-o', name + '.olean', path.name]
    log = out / (name + '.log')
    start = time.monotonic()
    with log.open('w', encoding='utf-8') as stream:
        result = subprocess.run(args, cwd=out,
            env=os.environ | {'LEAN_PATH': os.pathsep.join(map(str, (out, build)))},
            stdout=stream, stderr=subprocess.STDOUT, timeout=3600)
    stdout = log.read_text(encoding='utf-8')
    axioms = re.findall(r'depends on axioms: \[([^\]]*)\]', stdout)
    clean = (result.returncode == 0 and (axioms or 'does not depend on any axioms' in stdout)
             and not re.search(r'\b(?:error|warning):|\bsorryAx\b', stdout)
             and all({n.strip() for n in report.split(',')} <= allowed for report in axioms))
    probe = import_probe(name) if clean else None
    clean = clean and probe['exit_status'] == 0 and not probe['stdout'].strip()
    rec = dict(import_check=probe, source=path.name, sha256=digest, source_commit=os.environ['GITHUB_SHA'],
               compiler=common.version, command=args, exit_status=result.returncode,
               seconds=round(time.monotonic()-start, 3), clean=bool(clean), stdout=stdout,
               olean_sha256=hashlib.sha256(obj.read_bytes()).hexdigest() if clean else None)
    (out / (name + '.receipt.json')).write_text(json.dumps(rec, indent=2)+'\n', encoding='utf-8')
    print(name, result.returncode, rec['seconds'], stdout[-800:], flush=True)
    if not clean:
        raise RuntimeError(name + ' failed its kernel or axiom audit')

def rank_table():
    from array import array
    by_end = [[] for _ in range(20)]
    for end in range(20):
        for d in range(1, end//3 + 1):
            by_end[end].append(sum(1 << (end-j*d) for j in range(4)))
    rank = bytearray(1<<20)
    conflicts = array('I', [0]) * (1<<20)
    for mask in range(1, 1<<20):
        end = mask.bit_length()-1
        previous = mask ^ (1<<end)
        edge = conflicts[previous] or next((ap for ap in by_end[end] if ap & mask == ap), 0)
        conflicts[mask] = edge
        if not edge:
            rank[mask] = rank[previous]+1
            continue
        best = 0
        while edge:
            point = edge & -edge
            best = max(best, rank[mask ^ point])
            edge ^= point
        rank[mask] = best
    assert hashlib.sha256(rank).hexdigest() == 'e7d07c87809a9c40c6c9d5042ffb881e4ec54879a2295368f279e5d93c02c1e5'
    return rank

def records():
    archive = root/'near33'/'gap-certificates.tar.xz'
    assert hashlib.sha256(archive.read_bytes()).hexdigest() == '603164fbcd18ba5d380e9ade1334d8c0e14c7637b6f82112f1c7ab7d1fc90b2c'
    with tarfile.open(archive, mode='r:xz') as packed:
        members = [m for m in packed.getmembers() if m.isfile() and Path(m.name).name == 'rank_geometry-tight.tsv']
        assert len(members) == 1
        data = packed.extractfile(members[0]).read()
    stamp = json.loads((root/'near33'/'gap-replay.json').read_bytes())
    assert hashlib.sha256(data).hexdigest() == stamp['sha256']['rank_geometry-tight.tsv']
    rows = [line.split() for line in data.decode('ascii').splitlines()]
    assert len(rows) == len({int(w) for w,b,code in rows}) == 20
    return {int(w): (int(b), code) for w,b,code in rows}

def parts_at(w, off, rank):
    blocked = off
    for d in range(1, 30):
        a = w >> d
        b = w >> (2*d)
        c = w << d
        e = w << (2*d)
        blocked |= (a & b & (w >> (3*d))) | (c & a & b) | (e & c & a) | ((w << (3*d)) & e & c)
    available = (~blocked >> 45) & ((1<<45)-1)
    cost, last = [0] + [46]*45, [0]*46
    for j in range(1, 46):
        for i in range(max(0,j-20), j):
            n = j-i
            score = cost[i] + rank[(available >> i) & ((1<<n)-1)]
            if score < cost[j]:
                cost[j], last[j] = score, n
    parts, j = [], 45
    while j:
        n = last[j]
        assert 1 <= n <= 20
        parts.append(n)
        j -= n
    return cost[45], list(reversed(parts))

def certificate(seed, target, code, rank, case):
    node = 0
    lines, references, used = [], {}, set()
    page = 0
    namespace = 'Erdos142Interval90.SparseRight'
    def emit_module(name, deps, body):
        header = ['import '+dep for dep in sorted(set(deps))]
        header += ['', 'namespace '+namespace,
                   'open FourTermInterval Erdos142Interval90.PhysicalDecision',
                   'open Erdos142Interval90.PhysicalMaskedDecision',
                   'set_option maxRecDepth 65536', 'set_option maxHeartbeats 0', '']
        compile_module(name, '\n'.join(header+body+['end '+namespace, '']))
    def flush():
        nonlocal page
        if not lines:
            return
        name = f'SparseRight{case}Page{page:03}'
        locals_ = [line.split()[1] for line in lines if line.startswith('def ')]
        deps = ['PhysicalMaskedDecision'] + [references[r] for r in sorted(used) if r in references]
        emit_module(name, deps, lines + ['#print axioms '+locals_[-1]+'Ok'])
        references.update({r:name for r in locals_})
        lines.clear()
        used.clear()
        page += 1
    def descend(w, off):
        nonlocal node
        symbol = ord(code[node]) - ord('0')
        term = f'cert{case}n{node}'
        node += 1
        if symbol == 0:
            cost, parts = parts_at(w, off, rank)
            assert cost <= target
            expr = '.leaf [' + ', '.join(map(str, parts)) + ']'
            proof = 'by decide +kernel'
        else:
            assert 1 <= symbol <= 45
            j = 44 + symbol
            bit = 1<<j
            assert not ((w|off) & bit)
            left, right = descend(w, off|bit), descend(w|bit, off)
            used.update([left,right])
            expr = f'.split {j} {left} {right}'
            proof = f'split_checked (by decide) {left}Ok {right}Ok'
        lines.extend([f'def {term} : Certificate := {expr}',
                      f'theorem {term}Ok : check {target} {w} {off} {term} = true := {proof}', ''])
        if len(lines) >= 72:
            flush()
        return term
    result = descend(seed, 0)
    assert node == len(code)
    flush()
    emit_module('SparseRight'+str(case), ['PhysicalMaskedDecision',references[result]], [
        f'theorem limit{case} {{s : Nat → Bool}} (free : Free s 90) (known : Known s {seed}) :',
        f'    count s 45 45 ≤ {target} := sound free {result} {target} {seed} 0 known (by simp) {result}Ok',
        f'#print axioms limit{case}'])

def main():
    if not common.args.prepared:
        common.bootstrap()
        from native_project import configure
        stock, _, _ = configure(build, common.args.prior.resolve(), lean)
        dirs = [root/'physical-checked',root]+[root.parent/p for p in ('boundary','lean','extrema','forest','unit','affine','joins','halves')]
        def ensure(name):
            if name == 'Std' or (build/(name+'.olean')).is_file():
                return
            path = build/(name+'.lean')
            if not path.exists():
                original = next(folder/path.name for folder in dirs if (folder/path.name).is_file())
                shutil.copyfile(original, path)
            for dep in stock.imports(path):
                ensure(dep)
            stock.kernel(build, name)
        for name in ('PackedFree','AvailabilityCatalogue','GroupedMask','MaskCapacity'):
            ensure(name)
    for name in ('DenseWindowWitness','SparsePair','PhysicalMaskedDecision'):
        compile_module(name, (source/(name+'.lean')).read_text(encoding='utf-8'))
    rank, inputs = rank_table(), records()
    assert [len(inputs[w][1]) for w in (30169697579521,32677034834176)] == [357,133]
    for i, w in enumerate((30169697579521,32677034834176)):
        bound, code = inputs[w]
        assert bound == 15
        certificate(w, bound, code, rank, i)
    compile_module('SparseExact36', (source/'SparseExact36.lean').read_text(encoding='utf-8'))

if __name__ == '__main__':
    main()
