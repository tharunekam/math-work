#!/usr/bin/env python3
"""Prepare a bounded-memory layout without changing any declaration of full V8."""
import hashlib
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
P = ROOT/'c3333-pattern-normalization-review-v7/PatternNormalization35Review.lean'
NAMESPACE = 'Packing35.PatternNormalizationReview'
N = 'namespace '+NAMESPACE+'\n'
END = 'end '+NAMESPACE
PARTS = [
    ('PatternCatalogIndex35Review', ['PhysicalSymmetry35Review'], None),
    ('PatternRepresentatives35Review', ['PatternCatalogIndex35Review'], 'def representativeIndices'),
    ('PatternBounds35Review', ['PatternCatalogIndex35Review'], 'theorem pattern_bounds'),
    ('PatternTranspose35Review', ['PatternCatalogIndex35Review'], 'theorem pattern_transpose'),
    ('PatternDistinct35Review', ['PatternCatalogIndex35Review'], '/-- A finite fact about these'),
    ('PatternFlags35Review', ['PatternRepresentatives35Review'], '/-- Saved interface flag numbering'),
    ('PatternNormalization35Review', ['PatternFlags35Review', 'PatternBounds35Review',
                                      'PatternTranspose35Review', 'PatternDistinct35Review'], 'def nwHoles'),
]
sha = lambda b: hashlib.sha256(b).hexdigest()

def main():
    s = P.read_text()
    assert sha(s.encode()) == 'cd45b005755ffb61a1978202db826100503360cd41fc8adb7ab871d017c13265'
    pre, inner = s.split(N)
    inner, trailer = inner.split('#print axioms ', 1)
    assert s.count(END) == 1 and trailer.strip().endswith(END)
    assert not re.search(r'^(private |section |namespace |end |local )', inner, re.M)
    starts = [0] + [inner.index('\n'+mark)+1 for _,_,mark in PARTS[1:]] + [len(inner)]
    assert starts == sorted(starts)
    chunks = [inner[a:b] for a,b in zip(starts,starts[1:])]
    assert ''.join(chunks) == inner
    names = re.findall(r'^theorem (\w+)', inner, re.M)
    assert names == re.findall(r'^#print axioms (\w+)$', '#print axioms '+trailer, re.M)
    req = json.loads((ROOT/'hosted-lean-bridges-v8/helper-request.json').read_text())
    original = req['modules'][-1]['declarations']
    assert [NAMESPACE+'.'+n for n in names] == original
    opts = pre[pre.index('set_option maxRecDepth'):].strip()+'\n'
    output = HERE/'derived'
    output.mkdir(exist_ok=True)
    inventory = []
    for (module,imports,_),chunk in zip(PARTS,chunks):
        new_names = re.findall(r'^theorem (\w+)', chunk, re.M)
        header = '\n'.join('import '+p for p in imports)+'\n\n'+opts+'\n'+N
        footer = '\n'.join('#print axioms '+n for n in new_names)+'\n\n'+END+'\n'
        content = (header+chunk+footer).encode()
        path = output/(module+'.lean')
        if path.exists(): assert path.read_bytes() == content
        else: path.write_bytes(content)
        inventory.append({'module':module,'imports':imports,'body_sha256':sha(chunk.encode()),
                          'sha256':sha(content),'bytes':len(content),'reports':new_names})
    assert [len(m['reports']) for m in inventory] == [8,4,2,1,1,2,8]
    assert [n for m in inventory for n in m['reports']] == names
    print(json.dumps({'base_source_sha256':sha(s.encode()),'modules':inventory,
                      'source_body_roundtrip_identical':True,'unchanged_public_reports':26,
                      'scope':'Every original declaration and definition, including its proof body and literals, is retained in its original namespace. Only module imports, headers and placement of axiom print commands differ. Separate processes permit per-component resource accounting. No kernel execution asserted.',
                      'kernel_checked':False},indent=2))

if __name__ == '__main__':
    main()
