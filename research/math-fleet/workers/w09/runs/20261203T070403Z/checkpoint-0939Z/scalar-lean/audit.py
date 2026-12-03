"""Verify successful compiler receipts and the axioms of each displayed theorem."""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

base = Path(__file__).resolve().parent
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
artifacts = {}
for name in sys.argv[1:]:
    source = base / (name + '.lean')
    log = base / (name + '.log')
    info = json.loads((base / (name + '.check.json')).read_text())
    assert info['exit_code'] == 0
    assert info['source_sha256'] == sha256(source.read_bytes()).hexdigest()
    assert info['log_sha256'] == sha256(log.read_bytes()).hexdigest()
    forbidden = re.compile(r'\b(sorry|admit|axiom|native_decide|unsafe)\b')
    assert not forbidden.search(source.read_text())
    rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", log.read_text())
    assert rows and len(rows) == sum(s.startswith('#print axioms') for s in source.read_text().splitlines())
    for theorem, axioms in rows:
        assert set(axioms.split(', ')) <= allowed, (theorem, axioms)
    artifacts[name] = {'source_sha256':info['source_sha256'], 'log_sha256':info['log_sha256'],
                       'axioms':dict((n,a.split(', ')) for n,a in rows)}
receipt = {'kind':'research_helper_compilation', 'official_root_checker':False,
           'lean':'4.33.1', 'formal_conjectures':'9097e2f90e66d2f6244209cb1c07f7120d17ec53',
           'mathlib':'0df444a360eaa60ab8c11dca51a86af692955474', 'modules':artifacts}
(base/'axiom-audit.json').write_text(json.dumps(receipt,indent=2)+'\n')
print('Audited:', ', '.join(artifacts))
