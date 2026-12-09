"""Recheck the 32 original base/cell pairs and their exact assembly type."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import tarfile


HERE = Path(__file__).resolve().parent
WORK = HERE.parents[1]
COMMIT = '2c0e1cb6c69276f41c1541fc965a1f1e6b5e1e13'


def list_rhs(source, name):
    return re.search(r'^def ' + name + r' : List Nat := \[([^\]]*)\]', source, re.M)[1]


def numbers(literal):
    return [int(x.strip(), 0) for x in literal.split(',') if x.strip()]


def run():
    batch = subprocess.check_output(
        ['git', '-C', str(WORK / 'relay'), 'show', COMMIT + ':lemmas/WitegOrdinaryBatch32Be24.lean'])
    official = (WORK / 'numeric/original.lean').read_bytes()
    receipt = json.loads((HERE / 'assembly-receipt.json').read_text())
    manifest = json.loads((HERE / 'binding.json').read_text())
    assert sha256(batch).hexdigest() == receipt['source_sha256'] == manifest['batch_source_sha256']
    assert sha256(official).hexdigest() == manifest['registered_sha256']
    assert receipt['result'] == 'accepted' and all(r['exit_code'] == 0 for r in receipt['commands'])
    with tarfile.open(HERE / 'native-replay-90.tar.gz') as archive:
        assert len(archive.getnames()) == len(set(archive.getnames())) == 90
        assert json.load(archive.extractfile('WitegOrdinaryBatch32Be24.json')) == receipt
        for n in archive.getnames():
            entry = json.load(archive.extractfile(n))
            assert entry['result'] == 'accepted' and len(entry['commands']) == 2
            assert all(r['exit_code'] == 0 for r in entry['commands'])
    source = batch.decode()
    assert 'theorem checked_cells : verify .ordinary bases cells = true := by' in source
    local = (HERE / 'WitegBe24Inputs324f.lean').read_text()
    type_bridge = (HERE / 'WitegBe24TypeBridge324f.lean').read_text()
    for name in ['bases', 'cells']:
        original = list_rhs(source, name)
        assert original == list_rhs(local, name) == list_rhs(type_bridge, name)
    ws, cs = (numbers(list_rhs(source, name)) for name in ['bases', 'cells'])
    text = official.decode()
    full_ws = numbers(list_rhs(text, 'ordinaryRows'))
    order = re.search(r'^def ordinaryCells := (.+)$', text, re.M)[1].split(' ++ ')
    full_cs = [c for name in order for c in numbers(list_rhs(text, name))]
    assert len(full_ws) == len(full_cs) == len(set(full_ws)) == 849
    pairs = dict(zip(full_ws, full_cs, strict=True))
    assert all(pairs[w] == c for w, c in zip(ws, cs, strict=True))
    assert [full_ws.index(w) for w in ws] == manifest['indices']
    selected = json.loads((HERE.parent / 'remainder/selection.json').read_text())['selection']
    thirty = [r['base'] for r in selected]
    assert len(ws) == 32 and len(thirty) == 30 and len(set(ws + thirty + [10949, 15373, 15629])) == 65
    print('32 registered pairs, 65 disjoint checked bases, 784 ordinary pairs remaining.')


if __name__ == '__main__':
    run()
