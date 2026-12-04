"""Check every Lean ordinal decoding and each grouped leaf's use of it."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

HERE = Path(__file__).resolve().parent
RULES = HERE.parent / 'direct-data/encode.py'
GROUPS = HERE.parent / 'clustered/Groups.lean'
MANIFEST = HERE.parent / 'clustered/manifest.json'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def run(cmd, cwd):
    start = monotonic()
    p = subprocess.run(cmd, cwd=cwd, text=True, capture_output=True)
    if p.returncode:
        raise RuntimeError((p.args, p.returncode, p.stdout, p.stderr))
    return dict(command=list(map(str, cmd)), exit=p.returncode, stdout=p.stdout,
                stderr=p.stderr, seconds=round(monotonic()-start, 3))


DRIVER = """
private def word (b : ByteArray) (v : Nat) : ByteArray :=
  (((b.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8

private def record (k i : Nat) : Nat :=
  W40Ordinal.ruleAt (decide (k ≤ 2)) (decide (k%2 = 1)) i

private def rootBytes (k : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for i in [0:35750] do b := word b (record k i)
  return b

private def groupBytes (cases : List (Nat × Nat)) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for (k,g) in cases do
    for page in W40ClusterGroups.pieces g do
      for i in page do b := word (word b i) (record k i)
  return b

def main : IO Unit := do
  for k in [1:5] do IO.FS.writeBinFile ("case" ++ toString k ++ ".bin") (rootBytes k)
  IO.FS.writeBinFile "groups.bin" (groupBytes @@CASES@@)
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lean', type=Path)
    args = parser.parse_args()
    lean = args.lean.resolve()
    manifest = json.loads(MANIFEST.read_bytes())
    spec = importlib.util.spec_from_file_location('reference', RULES)
    reference = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reference)
    expected = {k: list(reference.rules(k)) for k in range(1, 5)}
    source = (HERE / 'RuleOrdinal.lean').read_text()
    bs = {True: 'true', False: 'false'}
    sample = []
    for tag in range(10):
        rows = [i for i, r in enumerate(expected[1]) if r%16 == tag]
        sample.extend((1, i) for i in [rows[0], rows[len(rows)//2], rows[-1]])
    sample.extend((1, i) for i in range(8))
    sample.extend((k, i) for k in expected for i in range(35744, 35750))
    tests = []
    for k, i in sorted(set(sample)):
        name = f'case{k}row{i}'
        expr = f'W40Ordinal.ruleAt {bs[k<=2]} {bs[k%2==1]} {i}'
        tests.append(f'theorem {name} : {expr} = {expected[k][i]} := by decide +kernel\n#print axioms {name}')
    cases = [(r['canonical_case'], r['group']) for r in manifest['cases']]
    assert len(cases) == 150 and {g for _, g in cases} == set(range(75))
    array = '[' + ','.join(f'({k},{g})' for k,g in cases) + ']'
    with TemporaryDirectory() as tmp:
        cwd = Path(tmp)
        host = cwd / 'Verify.lean'
        host.write_text(source + '\n' + GROUPS.read_text() + '\n' + DRIVER.replace('@@CASES@@', array))
        kernel = cwd / 'Spot.lean'
        kernel.write_text(source + '\n' + '\n'.join(tests) + '\n')
        kernel_receipt = run([lean, '-j1', '-s', '131072', kernel.name], cwd)
        full_receipt = run([lean, '-j1', '-s', '131072', '--run', host.name], cwd)
        assert kernel_receipt['stdout'].count('does not depend on any axioms') == len(tests)
        roots = {}
        for k, rows in expected.items():
            actual = (cwd / f'case{k}.bin').read_bytes()
            expect = b''.join(struct.pack('<I', r) for r in rows)
            assert actual == expect, f'case {k} mismatches reference'
            roots[k] = dict(records=len(rows), little_endian_u32_sha256=sha(actual))
        grouped = (cwd / 'groups.bin').read_bytes()
        cursor = 0
        for k, g in cases:
            group = manifest['groups'][g]
            n = 6 + group['original_nonunit_count']
            pairs = list(struct.iter_unpack('<II', grouped[cursor:cursor+8*n]))
            cursor += 8*n
            ids = [i for i, _ in pairs]
            assert ids[-6:] == list(range(35744,35750))
            assert sha((' '.join(map(str, ids[:-6]))+'\n').encode()) == group['zero_based_nonunit_ids_sha256']
            assert all(r == expected[k][i] for i,r in pairs)
        assert cursor == len(grouped)
        rec = dict(version=subprocess.check_output([lean, '--version'],text=True).strip(),
                   source_sha256=sha(source.encode()), reference_sha256=sha(RULES.read_bytes()),
                   groups_sha256=sha(GROUPS.read_bytes()), manifest_sha256=sha(MANIFEST.read_bytes()),
                   spot_source_sha256=sha(kernel.read_bytes()), spot_checks=len(tests),
                   spot_kernel=kernel_receipt, enumeration_source_sha256=sha(host.read_bytes()),
                   enumeration=full_receipt, roots=roots, groups=75, leaves=150,
                   grouped_records=cursor//8, grouped_u32_pairs_sha256=sha(grouped))
        (HERE/'receipt.json').write_text(json.dumps(rec,indent=2)+'\n')
        print({k: rec[k] for k in ('spot_checks','groups','leaves','grouped_records','roots')},flush=True)


if __name__ == '__main__':
    main()
