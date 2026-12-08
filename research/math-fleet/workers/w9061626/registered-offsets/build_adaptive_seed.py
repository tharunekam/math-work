"""Generate independently checkable Lean blocks using exactly the certificates accessed in each block."""
import argparse
import contextlib
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import tarfile
import tempfile

os.environ["OWNER36_MASK_TABLE"] = "inherited-cofactor-rows.tsv.gz"
import inherited_sparse as evaluator
import build_sparse_dictionary as dictionary
import perfect_mask_tables as perfect
from assemble_sparse_tree import base, paired_numeral

ROOT = Path(__file__).resolve().parent
SUPPORT = ("rank-tables.txt", "MaskLookup.fragment", "Owner36Seed25RowPilot.lean",
           "ConcreteOracle.fragment", "Owner36Seed25Authenticated.lean")

class Observed(dict):
    def __init__(self, data):
        super().__init__(data)
        self.used = set()

    def get(self, key, default=None):
        if key in self:
            self.used.add(key)
        return super().get(key, default)

def trace(seed, offset, stream):
    state = ((2, 0), (3, seed - 35))
    position = offset - 35
    if not all(0 < abs(position - mark) < 36 for _, mark in state):
        assert not stream
        return
    symbols = iter(int(letter, 32) for letter in stream)
    def visit(owners, allowed):
        bits = next(symbols)
        assert 0 < bits < 2**len(owners)
        for index in range(len(owners)):
            if bits >> index & 1:
                allowed = evaluator.pivot(owners, len(owners) - index - 1, allowed)
        if allowed:
            assert len(owners) < 5
            for new in range(-35, 36):
                if all(0 < abs(new - old) < 36 for _, old in owners):
                    visit(owners + ((evaluator.OWNERS[len(owners)], new),), allowed)
    visit(state + ((23, position),), 2**47-1)
    assert next(symbols, None) is None

def combine(names):
    if len(names) == 1:
        return names[0]
    mid = len(names) // 2
    return f'(combineBlocks {combine(names[:mid])} {combine(names[mid:])})'

def build(seed):
    evaluator.norm = Observed(evaluator.norm)
    evaluator.masks = Observed(evaluator.masks)
    rows = base.read_rows()
    groups = [g for g in json.loads((ROOT / 'inherited/groups.json').read_text()) if g['seed'] == seed]
    assert groups[0]['lo'] == 0 and groups[-1]['hi'] == 71
    for previous, following in zip(groups, groups[1:]):
        assert previous['hi'] == following['lo']
    out = ROOT / 'local-dictionary'
    archive = out / f'adaptive-seed-{seed}.tar.gz'
    manifest = dict(seed=seed, nodes=0, groups=[], modules={})
    imports = []
    conclusions = []
    with gzip.open(ROOT / 'inherited-cofactor-rows.tsv.gz', 'rt') as source:
        lines = []
        for line in source:
            label, *fields = line.split()
            key = tuple(map(int, fields[:3] if label == 'N' else fields[:-1]))
            lines.append((label, key, line))
    def add(tar, name, source):
        data = source.encode()
        info = tarfile.TarInfo(name + '.lean')
        info.size = len(data)
        tar.addfile(info, io.BytesIO(data))
        manifest['modules'][name] = hashlib.sha256(data).hexdigest()
    with tarfile.open(archive.with_suffix('.tmp'), 'w:gz') as tar:
        for number, group in enumerate(groups):
            lo, hi = group['lo'], group['hi']
            evaluator.norm.used.clear()
            evaluator.masks.used.clear()
            for j in range(lo, hi):
                trace(seed, j, rows[seed, j])
            subset = ''.join(line for label, key, line in lines
                             if key in (evaluator.norm.used if label == 'N' else evaluator.masks.used))
            name = f'Owner36Adaptive{seed}G{number:02d}'
            with tempfile.TemporaryDirectory(dir=out) as scratch:
                stage = Path(scratch)
                for filename in SUPPORT:
                    (stage / filename).symlink_to(ROOT / filename)
                dictionary.ROOT = perfect.p = stage
                (stage / 'local-mask-tables.tsv.gz').write_bytes(gzip.compress(subset.encode(), mtime=0))
                with contextlib.redirect_stdout(io.StringIO()):
                    dictionary.main('local', 'Reduced')
                source = (stage / 'ReducedDictionary.fragment').read_text()
                template = (ROOT / 'ConcreteOracle.fragment').read_text()
                begin, end = template.index('      by_cases flag :'), template.index('\ndef fieldGood')
                source = source.replace('\ndef fieldGood', template[begin:end]+'\ndef fieldGood', 1)
                statistics = json.loads((stage / 'reduced-dictionary.json').read_text())
            data_name = name+'Data'
            add(tar, data_name, f'import Owner36CofactorOracle\nnamespace {name}\n'+source+f'\nend {name}\n')
            result_name = name+'Result'
            code=[f'import {data_name}', 'import Owner36LookupBlocks', '',
                  'namespace A325480Modular.AnchorCertificate',
                  f'local instance : LookupSource := ⟨{name}.Owner36FullChecks.packedOracle, {name}.Owner36FullChecks.allAuthentic⟩', '']
            claims=[]
            for j in range(lo,hi):
                claim=f'adaptive_{seed}_{j}'
                code+=['set_option maxRecDepth 1000000 in','set_option maxHeartbeats 0 in',
                       f'private theorem {claim} : Covered {seed} {j} {j+1} :=',
                       f'  block_of (code := {paired_numeral(rows[seed,j])}) (by decide +kernel)', '']
                claims.append(claim)
            claim=f'adaptive_{seed}_span_{lo}_{hi}'
            code += [f'theorem {claim} : Covered {seed} {lo} {hi} :=', '  '+combine(claims),
                     '#print axioms '+claim, 'end A325480Modular.AnchorCertificate','']
            add(tar,result_name,'\n'.join(code))
            imports.append('import '+result_name)
            conclusions.append(claim)
            manifest['groups'].append(dict(lo=lo,hi=hi,nodes=group['nodes'],data=data_name,
                                           result=result_name,arithmetic=statistics))
            manifest['nodes']+=group['nodes']
        code=imports+['','namespace A325480Modular.AnchorCertificate',
              'open private checkOwnerSeed from OMAReductions.R_oeis_a325480_R1_H3_R2',
              f'theorem checkedAdaptiveSeed{seed} : checkOwnerSeed 36 {seed} = true :=',
              '  seed_of '+combine(conclusions), f'#print axioms checkedAdaptiveSeed{seed}',
              'end A325480Modular.AnchorCertificate','']
        add(tar, f'Owner36AdaptiveSeed{seed}', '\n'.join(code))
    archive.with_suffix('.tmp').replace(archive)
    manifest['archive_sha256']=hashlib.sha256(archive.read_bytes()).hexdigest()
    (out / f'adaptive-seed-{seed}.json').write_text(json.dumps(manifest,indent=2)+'\n')
    print(seed, len(groups),manifest['nodes'], archive.stat().st_size, manifest['archive_sha256'],flush=True)

if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('seed',type=int,choices=range(25,35))
    build(p.parse_args().seed)
